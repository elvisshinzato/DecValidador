#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
DecValidador — Desenvolvido por DecMed
À esquerda o resumo do arquivo, à direita o
XML editável e embaixo as mensagens (erros e avisos) para decidir o que
corrigir, com a tabela de domínio do campo defeituoso embaixo à direita
(busca por código ou descrição; clicar num valor preenche o campo).
O arquivo é validado primeiro na versão que ele apresenta (ex.: 3.03.01
é criticado como 3.03.01); converter para a versão de destino é ação
separada e, ao converter, revalida na versão nova. Em regra, nada é
corrigido sem clicar; a única exceção é o nome do elemento da versão
(versaoPadrao na 3.x, Padrao na 4.x), renomeado automaticamente para o
nome certo da versão em que está validando, com aviso informativo.

Reutiliza a lógica do conversor_tiss.py: hash MD5 TISS, remoção de
nomeBeneficiario/nomeContratado na 4.03 e inserção de regimeAtendimento=01.

Uso com janela:  python decvalidador.py [arquivo.xml]
Teste sem janela: python decvalidador.py --analisar arquivo.xml [4.03.00]
"""
import base64
import hashlib
import json
import zlib
import unicodedata
import os
import re
import sys
import zipfile
import xml.etree.ElementTree as ET
from decimal import Decimal, InvalidOperation, ROUND_HALF_UP

ANS = "http://www.ans.gov.br/padroes/tiss/schemas"
ET.register_namespace("ans", ANS)
VERSAO_PROGRAMA = "1.7.31"
VERSOES = ["4.03.00", "4.02.00", "4.01.00", "4.00.01", "3.05.00", "3.04.01", "3.03.01"]

URL_RELEASES_GITHUB = ("https://api.github.com/repos/elvisshinzato/"
                       "DecValidador/releases/latest")
URL_REPO_GITHUB = "https://github.com/elvisshinzato/DecValidador"


def _versao_tupla(texto):
    """'v1.2.7' -> (1, 2, 7); texto sem número -> (0,)."""
    numeros = re.findall(r"\d+", str(texto or ""))
    return tuple(int(n) for n in numeros) or (0,)


def verificar_atualizacao_release(dados=None, versao_atual=None):
    """Consulta a última release pública no GitHub (sem token) e compara
    com a versão do programa. `dados` permite testar sem internet.
    Devolve dict com estado 'nova' ou 'atualizada', versão encontrada,
    resumo das novidades e URL de download do zip da release."""
    if dados is None:
        import urllib.request
        req = urllib.request.Request(
            URL_RELEASES_GITHUB,
            headers={"Accept": "application/vnd.github+json",
                     "User-Agent": f"DecValidador/{VERSAO_PROGRAMA}"})
        with urllib.request.urlopen(req, timeout=15) as resp:
            dados = json.loads(resp.read().decode("utf-8"))
    tag = dados.get("tag_name") or ""
    versao_nova = tag.lstrip("vV").strip()
    atual = versao_atual or VERSAO_PROGRAMA
    notas = (dados.get("body") or "").strip()
    resumo = "\n".join(l.strip() for l in notas.splitlines()
                       if l.strip())[:600]
    url_download = ""
    for asset in dados.get("assets") or []:
        nome = (asset.get("name") or "").lower()
        if nome.endswith(".zip"):
            url_download = asset.get("browser_download_url") or ""
            break
    return {
        "estado": ("nova" if _versao_tupla(versao_nova)
                   > _versao_tupla(atual) else "atualizada"),
        "versao_atual": atual,
        "versao_nova": versao_nova,
        "resumo": resumo,
        "url_download": url_download,
        "url_release": dados.get("html_url") or URL_REPO_GITHUB,
    }

# ---- Usuários e inscrição (Supabase) ----------------------------------
# A chave publishable é pública por desenho: quem protege os dados são
# as regras de acesso (RLS) e as funções no banco. A chave secreta de
# administrador nunca vai no programa.
SUPABASE_URL = "https://yalfcfapyyxiaifedvgn.supabase.co"
SUPABASE_CHAVE_PUBLICA = "sb_publishable_wTMlQqcWvRPBTUY_2ao1tw_W2E0_pIH"
EMAILS_ADMINISTRADORES = frozenset({
    "elvisshinzato@gmail.com",
    "shiynzato@gmail.com",
})
TOLERANCIA_SEM_INTERNET_DIAS = 3


class ErroConta(Exception):
    """Erro de conta já traduzido para linguagem simples (pt-BR)."""

    def __init__(self, mensagem, codigo=""):
        super().__init__(mensagem)
        self.codigo = codigo


class SemInternet(ErroConta):
    pass


def _mensagem_erro_conta(status, dados):
    codigo = ""
    if isinstance(dados, dict):
        codigo = str(dados.get("error_code") or dados.get("code") or "")
        texto = str(dados.get("msg") or dados.get("message")
                    or dados.get("error_description")
                    or dados.get("error") or "")
    else:
        texto = ""
    baixo = (codigo + " " + texto).lower()
    if "invalid_credentials" in baixo or "invalid login" in baixo:
        return "E-mail ou senha incorretos. Confira e tente de novo."
    if "email_not_confirmed" in baixo or "not confirmed" in baixo:
        return ("Este e-mail ainda não foi confirmado. Digite o código "
                "de 6 dígitos que enviamos para ele.")
    if "user_already_exists" in baixo or "already registered" in baixo:
        return "Já existe uma conta com este e-mail. Use \"Entrar\"."
    if "weak_password" in baixo or "password should be" in baixo:
        return "A senha está fraca. Use pelo menos 6 caracteres."
    if "otp_expired" in baixo or "token has expired" in baixo \
            or "invalid otp" in baixo or "otp" in baixo:
        return ("Código incorreto ou vencido. Confira o código mais "
                "recente no seu e-mail ou peça um novo.")
    if "over_email_send_rate_limit" in baixo or status == 429:
        return ("Muitos e-mails enviados em pouco tempo. Aguarde alguns "
                "minutos e tente de novo.")
    if "só o administrador" in baixo:
        return "Só o administrador pode fazer isso."
    if "bloqueada" in baixo:
        return "Esta conta está bloqueada. Fale com o suporte."
    if "ainda está válida" in baixo:
        return texto
    if status in (401, 403):
        return "Sua sessão venceu. Entre de novo com e-mail e senha."
    return "Não consegui concluir agora. Tente de novo em instantes."


def _supabase_json(metodo, caminho, dados=None, token_acesso=None):
    """Chama a API do Supabase e devolve o JSON. Erros viram ErroConta
    com mensagem simples; falta de rede vira SemInternet."""
    import urllib.error
    import urllib.request
    cabecalhos = {"apikey": SUPABASE_CHAVE_PUBLICA,
                  "Content-Type": "application/json",
                  "User-Agent": f"DecValidador/{VERSAO_PROGRAMA}"}
    if token_acesso:
        cabecalhos["Authorization"] = f"Bearer {token_acesso}"
    corpo = (json.dumps(dados).encode("utf-8")
             if dados is not None else None)
    req = urllib.request.Request(SUPABASE_URL + caminho, data=corpo,
                                 headers=cabecalhos, method=metodo)
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            texto = resp.read().decode("utf-8", "replace")
            return json.loads(texto) if texto.strip() else {}
    except urllib.error.HTTPError as e:
        texto = e.read().decode("utf-8", "replace")
        try:
            dados_erro = json.loads(texto) if texto.strip() else {}
        except ValueError:
            dados_erro = {}
        codigo = ""
        if isinstance(dados_erro, dict):
            codigo = str(dados_erro.get("error_code")
                         or dados_erro.get("code") or "")
        raise ErroConta(_mensagem_erro_conta(e.code, dados_erro),
                        codigo) from None
    except Exception:
        raise SemInternet(
            "Sem conexão com a internet. Confira a conexão e tente "
            "de novo.") from None


def _sessao_da_resposta(dados):
    if not isinstance(dados, dict) or not dados.get("access_token"):
        return None
    usuario = dados.get("user") or {}
    return {"access_token": dados["access_token"],
            "refresh_token": dados.get("refresh_token") or "",
            "email": (usuario.get("email") or "").strip().lower(),
            "nome": ((usuario.get("user_metadata") or {}).get("nome")
                     or "")}


def conta_entrar(email, senha):
    dados = _supabase_json(
        "POST", "/auth/v1/token?grant_type=password",
        {"email": email.strip().lower(), "password": senha})
    sessao = _sessao_da_resposta(dados)
    if not sessao:
        raise ErroConta("E-mail ou senha incorretos. Confira e tente "
                        "de novo.")
    return sessao


def normalizar_celular(celular):
    digitos = re.sub(r"\D", "", celular or "")
    if digitos.startswith("55") and len(digitos) in (12, 13):
        digitos = digitos[2:]
    return digitos


def celular_valido(celular):
    digitos = normalizar_celular(celular)
    return len(digitos) in (10, 11) and digitos[:2] != "00"


def conta_criar(nome, email, senha, empresa="", celular="",
                whatsapp_autorizado=False):
    """Cria a conta; devolve sessão se já vier confirmada, senão None
    (a pessoa digita o código de 6 dígitos do e-mail). Empresa, celular
    e o consentimento de WhatsApp vão nos metadados e são copiados para
    a inscrição pelo banco, com a data do consentimento."""
    from datetime import datetime, timezone
    dados = _supabase_json(
        "POST", "/auth/v1/signup",
        {"email": email.strip().lower(), "password": senha,
         "data": {"nome": nome.strip(), "empresa": empresa.strip(),
                  "celular": normalizar_celular(celular),
                  "whatsapp_autorizado": bool(whatsapp_autorizado),
                  "whatsapp_autorizado_em": (
                      datetime.now(timezone.utc).isoformat()
                      if whatsapp_autorizado else None)}})
    return _sessao_da_resposta(dados)


def conta_confirmar_codigo(email, codigo, tipo="signup"):
    dados = _supabase_json(
        "POST", "/auth/v1/verify",
        {"type": tipo, "email": email.strip().lower(),
         "token": re.sub(r"\D", "", codigo or "")})
    sessao = _sessao_da_resposta(dados)
    if not sessao:
        raise ErroConta("Código incorreto ou vencido. Confira o código "
                        "mais recente no seu e-mail ou peça um novo.")
    return sessao


def conta_reenviar_codigo(email):
    _supabase_json("POST", "/auth/v1/resend",
                   {"type": "signup", "email": email.strip().lower()})


def conta_pedir_recuperacao(email):
    _supabase_json("POST", "/auth/v1/recover",
                   {"email": email.strip().lower()})


def conta_trocar_senha(sessao, nova_senha):
    _supabase_json("PUT", "/auth/v1/user", {"password": nova_senha},
                   token_acesso=sessao["access_token"])


def conta_renovar_sessao(refresh_token):
    dados = _supabase_json(
        "POST", "/auth/v1/token?grant_type=refresh_token",
        {"refresh_token": refresh_token})
    sessao = _sessao_da_resposta(dados)
    if not sessao:
        raise ErroConta("Sua sessão venceu. Entre de novo com e-mail "
                        "e senha.")
    return sessao


def conta_sair(sessao):
    try:
        _supabase_json("POST", "/auth/v1/logout", {},
                       token_acesso=sessao["access_token"])
    except ErroConta:
        pass  # sair localmente vale mesmo se a rede falhar


def conta_verificar_acesso(sessao):
    dados = _supabase_json("POST", "/rest/v1/rpc/verificar_acesso", {},
                           token_acesso=sessao["access_token"])
    if isinstance(dados, list) and dados:
        linha = dados[0]
    elif isinstance(dados, dict):
        linha = dados
    else:
        linha = {"status": "sem_inscricao", "valido_ate": None,
                 "pode_usar": False}
    return {"status": linha.get("status") or "sem_inscricao",
            "valido_ate": linha.get("valido_ate"),
            "pode_usar": bool(linha.get("pode_usar"))}


def conta_pedir_renovacao(sessao):
    return _supabase_json("POST", "/rest/v1/rpc/pedir_renovacao", {},
                          token_acesso=sessao["access_token"])


def admin_listar_inscricoes(sessao):
    dados = _supabase_json(
        "GET",
        "/rest/v1/inscricoes?select=id,nome,email,empresa,celular,"
        "whatsapp_autorizado,whatsapp_autorizado_em,status,"
        "solicitado_em,aprovado_em,valido_ate,renovacao_solicitada_em"
        "&order=solicitado_em.desc",
        token_acesso=sessao["access_token"])
    return dados if isinstance(dados, list) else []


def admin_acao_inscricao(sessao, acao, usuario_id, dias=None):
    funcoes = {"aprovar": "aprovar_inscricao",
               "recusar": "recusar_inscricao",
               "bloquear": "bloquear_inscricao",
               "prorrogar": "prorrogar_inscricao"}
    dados = {"p_usuario": usuario_id}
    if acao == "prorrogar":
        dados["p_dias"] = int(dias or 30)
    return _supabase_json("POST", f"/rest/v1/rpc/{funcoes[acao]}", dados,
                          token_acesso=sessao["access_token"])


def _pasta_dados_usuario():
    if os.name == "nt":
        base = os.environ.get("APPDATA") or os.path.expanduser("~")
    else:
        base = os.environ.get("XDG_CONFIG_HOME") or os.path.join(
            os.path.expanduser("~"), ".config")
    return os.path.join(base, "DecValidador")


def _arquivo_sessao():
    return os.path.join(_pasta_dados_usuario(), "sessao.json")


def sessao_salvar(sessao, ultima_conferencia=None):
    """Guarda só o refresh token (nunca a senha) e a última conferência
    válida, para a tolerância sem internet."""
    dados = {"refresh_token": sessao.get("refresh_token") or "",
             "email": sessao.get("email") or ""}
    if ultima_conferencia:
        dados["ultima_conferencia"] = ultima_conferencia
    try:
        os.makedirs(_pasta_dados_usuario(), exist_ok=True)
        with open(_arquivo_sessao(), "w", encoding="utf-8") as f:
            json.dump(dados, f)
        try:
            os.chmod(_arquivo_sessao(), 0o600)
        except OSError:
            pass
    except OSError:
        pass


def sessao_carregar():
    try:
        with open(_arquivo_sessao(), encoding="utf-8") as f:
            dados = json.load(f)
        return dados if isinstance(dados, dict) else {}
    except (OSError, ValueError):
        return {}


def sessao_apagar():
    try:
        os.remove(_arquivo_sessao())
    except OSError:
        pass


def _instante(texto):
    """ISO do Supabase -> datetime com fuso; None se não der."""
    from datetime import datetime, timezone
    if not texto:
        return None
    try:
        limpo = str(texto).replace("Z", "+00:00")
        momento = datetime.fromisoformat(limpo)
        if momento.tzinfo is None:
            momento = momento.replace(tzinfo=timezone.utc)
        return momento
    except ValueError:
        return None


def formatar_data_br(texto):
    momento = _instante(texto)
    return momento.astimezone().strftime("%d/%m/%Y") if momento else ""


def tolerancia_sem_internet(ultima_conferencia, agora=None):
    """True se a última conferência válida foi há até 3 dias e a
    validade ainda não passou."""
    from datetime import datetime, timedelta, timezone
    if not isinstance(ultima_conferencia, dict):
        return False
    conferido = _instante(ultima_conferencia.get("conferido_em"))
    valido_ate = _instante(ultima_conferencia.get("valido_ate"))
    agora = agora or datetime.now(timezone.utc)
    if not conferido or not valido_ate:
        return False
    return (agora - conferido <= timedelta(
        days=TOLERANCIA_SEM_INTERNET_DIAS) and valido_ate > agora)


TIPOS_GUIA = {
    "guiaSP-SADT": "SP/SADT",
    "guiaConsulta": "Consulta",
    "guiaResumoInternacao": "Resumo de Internação",
    "guiaHonorarios": "Honorário Individual",
    "guiaSolicInternacao": "Solicitação de Internação",
    "guiaSolicProrrogacao": "Solicitação de Prorrogação",
}
# Códigos que mudaram de uma versão para outra: {campo: {valor_antigo: valor_novo}}
# Só entram mapeamentos confirmados (/arquivos reais) — não inventar.
# tipoAtendimento 05 não existe na versão 4; o equivalente é 23 (19/12/2026).
MAPEAMENTOS_CODIGO_4X = {
    "tipoAtendimento": {"05": "23"},
}

# Obrigatoriedade (19/12/2026): campo em branco ou faltante só é
# ERRO se for obrigatório; opcional em branco vira no máximo AVISO e
# opcional faltando não vira crítica nenhuma. Listas editáveis: para mudar
# a classificação de um campo, mova o nome de um conjunto para o outro.
# Obrigatórios conhecidos — faltando ou em branco = erro. São os campos
# com crítica própria no programa (cabeçalho da transação, versão, hash,
# cabecalhoGuia, nomeContratadoSolicitante, regimeAtendimento na 4.03)
# mais identificadores presentes em todas as guias dos arquivos reais.
CAMPOS_OBRIGATORIOS = {
    # cabeçalho da transação / arquivo
    "tipoTransacao", "sequencialTransacao", "dataRegistroTransacao",
    "horaRegistroTransacao", "registroANS", "Padrao", "versaoPadrao",
    "hash", "numeroLote",
    # guia
    "numeroGuiaPrestador", "nomeContratadoSolicitante",
    "regimeAtendimento", "codigoPrestadorNaOperadora", "numeroCarteira",
    # CBOS presente tem que estar preenchido — vazio NÃO pode excluir a
    # linha, tem que preencher (19/12/2026). CBOS ausente não gera
    # crítica (sem evidência de que a ausência invalide).
    "CBOS",
}
# Opcionais conhecidos — em branco = aviso (não invalida), faltando = nada.
# ausenciaCodValidacao: não aparece em nenhum arquivo real conhecido e só
# faz sentido quando não há codValidacao (no Amil_327S o codValidacao
# estava preenchido).
# Qualquer outro campo desconhecido em branco também é só aviso.
CAMPOS_OPCIONAIS = {
    "ausenciaCodValidacao", "codValidacao",
}

# Aproximação de valores (19/12/2026): "campos que têm valor podem
# ter aproximação de valores, se tiver tem que corrigir".
# Critério adotado:
# - Valor monetário (qualquer elemento folha valor*: valorProcedimento,
#   valorUnitario, valorTotal, valorTotalGeral e os componentes do bloco
#   valorTotal) tem que ter no máximo 2 casas decimais. Mais que isso é
#   ERRO, com correção arredondando para 2 casas (comercial, half-up).
# - Soma × informado: diferença de até R$ 0,01 (1 centavo) POR GUIA
#   divergente é tratada como aproximação/arredondamento; a correção
#   ajusta o total informado para a soma exata. Diferença maior é
#   divergência comum.
# - Item executado: valorUnitario × quantidadeExecutada (×
#   reducaoAcrescimo, quando presente) × valorTotal do item — diferença
#   de até R$ 0,01 é aproximação, com correção do valorTotal do item;
#   maior que isso é erro sem correção automática (conferir na mão).
CENTAVO = Decimal("0.01")

# Lista de conformidade — tabelas de domínio TISS (19/12/2026):
# "se eu colocar um CBOS que não existe ele tem que validar e retornar
# CBOS inválido, assim vale para TipoAtendimento, e tantos outros
# elementos que têm valores que não podem ser inseridos".
# Fonte das listas: Tabelas de Domínio do Padrão TISS, versão 4.03.00
# (PDF hospedado pela CAMED, julho/2026):
# https://www.camed.com.br/storage/pages/tisstuss/manual-tiss-4-3.pdf
# Conferido também na ANS FHIR Tabela 24 CBO
# (https://fhir-hm.ans.gov.br/CodeSystem-tuss-24.html) e tipo de
# atendimento (https://fhir-hm.ans.gov.br/ValueSet-tipo-atendimento.html),
# versão 202309 — onde divergem do PDF 4.03, vale o PDF 4.03 (ex.:
# tipoAtendimento 05 existia na lista antiga e não existe na versão 4;
# o equivalente é 23, regra confirmada).
# atendimentoRN: domínio S/N (presente assim em todos os arquivos reais).
# tipoTransacao NÃO é validado por lista: não foi encontrada a lista de
# valores na fonte baixada (só ENVIO_LOTE_GUIAS nos arquivos reais) e
# validar só esse valor geraria falso positivo em outras mensagens.
# codValidacao também não tem lista de domínio (é o token do
# beneficiário); quem tem lista é ausenciaCodValidacao (Tabela 74).
# Dicionário editável: para acrescentar um campo ou valor, basta incluir
# aqui — a crítica em analisar() usa esta estrutura.
DOMINIOS = {
    "tipoAtendimento": {"tabela": "Tabela 50 - Tipo de Atendimento", "valores": {
        "01": "Remoção", "02": "Pequena Cirurgia", "03": "Outras Terapias",
        "04": "Consulta", "08": "Quimioterapia", "09": "Radioterapia",
        "10": "Terapia Renal Substitutiva (TRS)",
        "13": "Pequeno atendimento (sutura, gesso e outros)", "23": "Exame"}},
    "tipoConsulta": {"tabela": "Tabela 52 - Tipo de Consulta", "valores": {
        "1": "Primeira Consulta", "2": "Retorno", "3": "Pré-natal",
        "4": "Por encaminhamento"}},
    "caraterAtendimento": {"tabela": "Tabela 23 - Caráter do Atendimento", "valores": {
        "1": "Eletivo", "2": "Urgência/Emergência"}},
    "indicacaoAcidente": {"tabela": "Tabela 36 - Indicador de Acidente", "valores": {
        "0": "Trabalho", "1": "Trânsito", "2": "Outros", "9": "Não Acidente"}},
    "regimeAtendimento": {"tabela": "Tabela 76 - Regime de atendimento", "valores": {
        "01": "Ambulatorial", "02": "Domiciliar", "03": "Internação",
        "04": "Pronto-socorro", "05": "TELESSAÚDE"}},
    "conselho": {"tabela": "Tabela 26 - Conselho Profissional", "valores": {
        "01": "Conselho Regional de Serviço Social (CRESS)",
        "02": "Conselho Regional de Enfermagem (COREN)",
        "03": "Conselho Regional de Farmácia (CRF)",
        "04": "Conselho Regional de Fonoaudiologia (CREFONO)",
        "05": "Conselho Regional de Fisioterapia e Terapia Ocupacional (CREFITO)",
        "06": "Conselho Regional de Medicina (CRM)",
        "07": "Conselho Regional de Nutrição (CRN)",
        "08": "Conselho Regional de Odontologia (CRO)",
        "09": "Conselho Regional de Psicologia (CRP)",
        "10": "Outros Conselhos",
        "11": "Conselho Regional de Biologia (CRBio)",
        "12": "Conselho Regional de Biomedicina (CRBM)",
        "13": "Conselho Regional de Educação Física (CREF)",
        "14": "Conselho Regional de Medicina Veterinária (CRMV)",
        "15": "Conselho Regional de Técnicos em Radiologia (CRTR)"}},
    "conselhoProfissional": {"tabela": "Tabela 26 - Conselho Profissional", "valores": {
        "01": "Conselho Regional de Serviço Social (CRESS)",
        "02": "Conselho Regional de Enfermagem (COREN)",
        "03": "Conselho Regional de Farmácia (CRF)",
        "04": "Conselho Regional de Fonoaudiologia (CREFONO)",
        "05": "Conselho Regional de Fisioterapia e Terapia Ocupacional (CREFITO)",
        "06": "Conselho Regional de Medicina (CRM)",
        "07": "Conselho Regional de Nutrição (CRN)",
        "08": "Conselho Regional de Odontologia (CRO)",
        "09": "Conselho Regional de Psicologia (CRP)",
        "10": "Outros Conselhos",
        "11": "Conselho Regional de Biologia (CRBio)",
        "12": "Conselho Regional de Biomedicina (CRBM)",
        "13": "Conselho Regional de Educação Física (CREF)",
        "14": "Conselho Regional de Medicina Veterinária (CRMV)",
        "15": "Conselho Regional de Técnicos em Radiologia (CRTR)"}},
    "UF": {"tabela": "Tabela 59 - Unidade da Federação", "valores": {
        "11": "Rondônia (RO)", "12": "Acre (AC)", "13": "Amazonas (AM)",
        "14": "Roraima (RR)", "15": "Pará (PA)", "16": "Amapá (AP)",
        "17": "Tocantins (TO)", "21": "Maranhão (MA)", "22": "Piauí (PI)",
        "23": "Ceará (CE)", "24": "Rio Grande do Norte (RN)",
        "25": "Paraíba (PB)", "26": "Pernambuco (PE)", "27": "Alagoas (AL)",
        "28": "Sergipe (SE)", "29": "Bahia (BA)", "31": "Minas Gerais (MG)",
        "32": "Espírito Santo (ES)", "33": "Rio de Janeiro (RJ)",
        "35": "São Paulo (SP)", "41": "Paraná (PR)",
        "42": "Santa Catarina (SC)", "43": "Rio Grande do Sul (RS)",
        "50": "Mato Grosso do Sul (MS)", "51": "Mato Grosso (MT)",
        "52": "Goiás (GO)", "53": "Distrito Federal (DF)",
        "98": "Países Estrangeiros (EX)"}},
    "atendimentoRN": {"tabela": "atendimentoRN (S/N)", "valores": {
        "S": "Sim, atendimento a recém-nascido", "N": "Não"}},
    "ausenciaCodValidacao": {
        "tabela": "Tabela 74 - Motivos de ausência do código de validação",
        "valores": {
            "1": "Beneficiário internado",
            "2": "Beneficiário em situação de urgência/emergência",
            "3": "Intermitência/Instabilidade de sistemas e regularização "
                 "do atendimento após saída do beneficiário do prestador",
            "4": "Beneficiário se negou a transmitir o número do token",
            "5": "Beneficiário em coleta domiciliar",
            "6": "Material para exames enviado ao prestador por terceiros",
            "7": "Beneficiário não possui celular"}},
    "grauParticipacao": {"tabela": "Tabela 35 - Grau de Participação", "valores": {
        "00": "Cirurgião", "01": "Primeiro Auxiliar", "02": "Segundo Auxiliar",
        "03": "Terceiro Auxiliar", "04": "Quarto Auxiliar",
        "05": "Instrumentador", "06": "Anestesista",
        "07": "Auxiliar de Anestesista", "08": "Consultor",
        "09": "Perfusionista", "10": "Pediatra na sala de parto",
        "11": "Auxiliar SADT", "12": "Clínico", "13": "Intensivista"}},
    "grauPart": {"tabela": "Tabela 35 - Grau de Participação", "valores": {
        "00": "Cirurgião", "01": "Primeiro Auxiliar", "02": "Segundo Auxiliar",
        "03": "Terceiro Auxiliar", "04": "Quarto Auxiliar",
        "05": "Instrumentador", "06": "Anestesista",
        "07": "Auxiliar de Anestesista", "08": "Consultor",
        "09": "Perfusionista", "10": "Pediatra na sala de parto",
        "11": "Auxiliar SADT", "12": "Clínico", "13": "Intensivista"}},
    "sexo": {"tabela": "Tabela 43 - Sexo", "valores": {
        "1": "Masculino", "3": "Feminino"}},
    "codigoTabela": {
        "tabela": "Tabela 87 - Relação das Terminologias Unificadas na Saúde Suplementar",
        "valores": {
            "00": "Tabela própria das operadoras", "18": "Diárias, taxas e gases medicinais",
            "19": "Materiais e Órteses, Próteses e Materiais Especiais (OPME)",
            "20": "Medicamentos", "22": "Procedimentos e eventos em saúde",
            "23": "Caráter do atendimento", "24": "Classificação Brasileira de Ocupações (CBO)",
            "25": "Código da despesa", "26": "Conselho profissional", "27": "Débitos e créditos",
            "28": "Dentes", "29": "Diagnóstico por imagem",
            "30": "Escala de capacidade funcional (ECOG - Escala de Zubrod)",
            "31": "Estadiamento do tumor", "32": "Faces do dente",
            "33": "Finalidade do tratamento", "34": "Forma de pagamento",
            "35": "Grau de participação", "36": "Indicador de acidente",
            "37": "Indicador de débito ou crédito", "38": "Mensagens (glosas, negativas e outras)",
            "39": "Motivo de encerramento", "40": "Origem da guia", "41": "Regime de internação",
            "42": "Regiões da boca", "43": "Sexo", "44": "Situação inicial do dente",
            "45": "Status da solicitação", "46": "Status do cancelamento",
            "47": "Status da guia e do protocolo", "48": "Técnica utilizada",
            "49": "Tipo de acomodação", "50": "Tipo de atendimento",
            "51": "Tipo de atendimento em odontologia", "52": "Tipo de consulta",
            "53": "Tipo de demonstrativo", "54": "Tipo de guia", "55": "Tipo de faturamento",
            "56": "Natureza da guia", "57": "Tipo de internação", "58": "Tipo de quimioterapia",
            "59": "Unidade da federação", "60": "Unidade de medida", "61": "Via de acesso",
            "62": "Via de administração",
            "63": "Grupos de procedimentos e itens assistenciais para envio para ANS",
            "64": "Forma de envio de procedimentos e itens assistenciais para ANS",
            "68": "Categoria de despesa", "69": "Versão do componente de comunicação do padrão",
            "70": "Forma de envio de padrão",
            "71": "Tipo de atendimento por operadora intermediária",
            "72": "Tipo de identificação do beneficiário", "73": "Etapas de autorização",
            "74": "Motivos de ausência do código de validação", "75": "Cobertura especial",
            "76": "Regime de atendimento", "77": "Saúde ocupacional", "78": "Tipo de Pagamento",
            "79": "Modelos de Remuneração entre Operadoras e Prestadores",
            "80": "Formato do documento", "81": "Tipo do documento", "82": "Centro de Consumo",
            "87": "Tabelas de domínio", "90": "Tabela Própria Pacote Odontológico",
            "98": "Tabela Própria de Pacotes",
        }},
    # CBOS: Tabela 24 completa do PDF 4.03 (166 códigos de ocupações de
    # saúde). Código de 6 dígitos fora desta lista = CBOS inválido.
    "CBOS": {"tabela": "Tabela 24 - Classificação Brasileira de Ocupações (CBO)",
             "valores": {
            "201115": "Geneticista",
            "203015": "Pesquisador em Biologia de Micro-organismos e Parasitas",
            "213150": "Físico Médico", "221105": "Biólogo",
            "223204": "Cirurgião Dentista - Auditor",
            "223208": "Cirurgião Dentista - Clínico Geral",
            "223212": "Cirurgião Dentista - Endodontista",
            "223216": "Cirurgião Dentista - Epidemiologista",
            "223220": "Cirurgião Dentista - Estomatologista",
            "223224": "Cirurgião Dentista - Implantodontista",
            "223228": "Cirurgião Dentista - Odontogeriatra",
            "223232": "Cirurgião Dentista - Odontologista Legal",
            "223236": "Cirurgião Dentista - Odontopediatra",
            "223240": "Cirurgião Dentista - Ortopedista E Ortodontista",
            "223244": "Cirurgião Dentista - Patologista Bucal",
            "223248": "Cirurgião Dentista - Periodontista",
            "223252": "Cirurgião Dentista - Protesiólogo Bucomaxilofacial",
            "223256": "Cirurgião Dentista - Protesista",
            "223260": "Cirurgião Dentista - Radiologista",
            "223264": "Cirurgião Dentista - Reabilitador Oral",
            "223268": "Cirurgião Dentista - Traumatologista Bucomaxilofacial",
            "223272": "Cirurgião Dentista de Saúde Coletiva",
            "223276": "Cirurgião Dentista – Odontologia do Trabalho",
            "223280": "Cirurgião Dentista - Dentística",
            "223284": "Cirurgião Dentista - Disfunção Temporomandibular e Dor Orofacial",
            "223293": "Cirurgião-Dentista da Estratégia de Saúde da Família",
            "223505": "Enfermeiro", "223605": "Fisioterapeuta Geral",
            "223625": "Fisioterapeuta respiratória", "223630": "Fisioterapeuta neurofuncional",
            "223635": "Fisioterapeuta traumato-ortopédica funcional",
            "223640": "Fisioterapeuta osteopata", "223645": "Fisioterapeuta quiropraxista",
            "223650": "Fisioterapeuta acupunturista", "223655": "Fisioterapeuta esportivo",
            "223660": "Fisioterapeuta do trabalho", "223710": "Nutricionista",
            "223810": "Fonoaudiólogo", "223905": "Terapeuta Ocupacional", "223910": "Ortoptista",
            "225103": "Médico Infectologista", "225105": "Médico Acupunturista",
            "225106": "Médico Legista", "225109": "Médico Nefrologista",
            "225110": "Médico Alergista e Imunologista", "225112": "Médico Neurologista",
            "225115": "Médico Angiologista", "225118": "Médico Nutrologista",
            "225120": "Médico Cardiologista", "225121": "Médico Oncologista Clínico",
            "225122": "Médico Cancerologista Pediátrico", "225124": "Médico Pediatra",
            "225125": "Médico Clínico", "225127": "Médico Pneumologista",
            "225130": "Médico de Família e Comunidade", "225133": "Médico Psiquiatra",
            "225135": "Médico Dermatologista", "225136": "Médico Reumatologista",
            "225139": "Médico Sanitarista", "225140": "Médico do Trabalho",
            "225142": "Médico da Estratégia de Saúde da Família",
            "225145": "Médico em Medicina de Tráfego", "225148": "Médico Anatomopatologista",
            "225150": "Médico em Medicina Intensiva", "225151": "Médico Anestesiologista",
            "225155": "Médico Endocrinologista e Metabologista", "225160": "Médico Fisiatra",
            "225165": "Médico Gastroenterologista", "225170": "Médico Generalista",
            "225175": "Médico Geneticista", "225180": "Médico Geriatra",
            "225185": "Médico Hematologista", "225195": "Médico Homeopata",
            "225203": "Médico em Cirurgia Vascular", "225210": "Médico Cirurgião Cardiovascular",
            "225215": "Médico Cirurgião de Cabeça e Pescoço",
            "225220": "Médico Cirurgião do Aparelho Digestivo", "225225": "Médico Cirurgião Geral",
            "225230": "Médico Cirurgião Pediátrico", "225235": "Médico Cirurgião Plástico",
            "225240": "Médico Cirurgião Torácico", "225250": "Médico Ginecologista e Obstetra",
            "225255": "Médico Mastologista", "225260": "Médico Neurocirurgião",
            "225265": "Médico Oftalmologista", "225270": "Médico Ortopedista e Traumatologista",
            "225275": "Médico Otorrinolaringologista", "225280": "Médico Proctologista",
            "225285": "Médico Urologista", "225290": "Médico Cancerologista Cirúrgico",
            "225295": "Médico Cirurgião da Mão", "225305": "Médico Citopatologista",
            "225310": "Médico em Endoscopia", "225315": "Médico em Medicina Nuclear",
            "225320": "Médico em Radiologia e Diagnóstico por Imagem",
            "225325": "Médico Patologista", "225330": "Médico Radioterapeuta",
            "225335": "Médico Patologista Clínico / Medicina Laboratorial",
            "225340": "Médico Hemoterapeuta", "225345": "Médico Hiperbarista",
            "225350": "Médico Neurofisiologista", "239425": "Psicopedagogo",
            "251510": "Psicólogo Clínico", "251545": "Neuropsicólogo", "251550": "Psicanalista",
            "251605": "Assistente Social", "322205": "Técnico de Enfermagem",
            "322220": "Técnico de Enfermagem Psiquiátrica", "322225": "Instrumentador Cirúrgico",
            "322230": "Auxiliar de Enfermagem", "516210": "Cuidador de Idosos",
            "223435": "Farmacêutico industrial", "223430": "Farmacêutico em saúde pública",
            "223415": "Farmacêutico analista clínico", "223405": "Farmacêutico",
            "223420": "Farmacêutico de alimentos", "223440": "Farmacêutico toxicologista",
            "223445": "Farmacêutico hospitalar e clínico",
            "223425": "Farmacêutico práticas integrativas e complementares",
            "223565": "Enfermeiro da estratégia de saúde da família",
            "223560": "Enfermeiro sanitarista", "223555": "Enfermeiro puericultor e pediátrico",
            "223550": "Enfermeiro psiquiátrico", "223545": "Enfermeiro obstétrico",
            "223540": "Enfermeiro neonatologista", "223535": "Enfermeiro nefrologista",
            "223530": "Enfermeiro do trabalho", "223525": "Enfermeiro de terapia intensiva",
            "223520": "Enfermeiro de centro cirúrgico", "223515": "Enfermeiro de bordo",
            "223510": "Enfermeiro auditor", "223570": "Perfusionista", "223705": "Dietista",
            "223845": "Fonoaudiólogo em voz", "223830": "Fonoaudiólogo em linguagem",
            "223825": "Fonoaudiólogo em disfagia",
            "223835": "Fonoaudiólogo em motricidade orofacial",
            "223840": "Fonoaudiólogo em saúde coletiva", "223820": "Fonoaudiólogo em audiologia",
            "223815": "Fonoaudiólogo educacional", "225154": "Médico antroposófico",
            "999999": "CBO do prestador solicitante desconhecido ou não informado",
            "221205": "Biomédico", "224105": "Avaliador físico", "224110": "Ludomotricista",
            "224115": "Preparador de atleta", "224120": "Preparador físico",
            "224125": "Técnico de desporto individual e coletivo (exceto futebol)",
            "224130": "Técnico de laboratório e fiscalização desportiva",
            "224135": "Treinador profissional de futebol", "226305": "Musicoterapeuta",
            "225355": "Médico radiologista intervencionista",
            "239440": "Neuropsicopedagogo clinico", "239445": "Neuropsicopedagogo institucional",
            "251555": "Psicólogo acupunturista", "223915": "Psicomotricista",
            "226310": "Arteterapeuta", "226315": "Equoterapeuta", "322120": "Massoterapeuta",
            "322125": "Terapeuta holístico", "224140": "Profissional de educação física na saúde",
            "131220": "Gerontólogo", "226105": "Quiropraxista", "226110": "Osteopata",
            "226320": "Naturólogo", "322135": "Doula",
             }},
}
# Apelidos: mesmo domínio, nome da tag diferente no arquivo
# (CBO no profissionais, conselho/grauParticipacao já cadastrados).
DOMINIOS["CBO"] = DOMINIOS["CBOS"]



# ---------------------------------------------------------------- núcleo ----
def local(tag):
    return tag.rsplit("}", 1)[-1]


def find_all(root, name):
    return [e for e in root.iter() if local(e.tag) == name]


def texto_de(root, *nomes):
    for nome in nomes:
        for e in find_all(root, nome):
            if e.text and e.text.strip():
                return e.text.strip()
    return ""


def calcular_hash(root):
    """Hash TISS: MD5 (hex maiúsculo) da concatenação dos textos dos
    elementos, na ordem do documento, excluindo o próprio elemento hash."""
    textos = []
    for e in root.iter():
        if local(e.tag) == "hash":
            continue
        if e.text and e.text.strip():
            textos.append(e.text.strip())
    return hashlib.md5("".join(textos).encode("iso-8859-1", "replace")).hexdigest().upper()


def prefixo(texto):
    """Prefixo de namespace usado no arquivo (ex.: 'ans:'), se houver."""
    m = re.search(r"<(\w+):mensagemTISS\b", texto) or re.search(r"<(\w+):cabecalho\b", texto)
    return (m.group(1) + ":") if m else ""


def parse_valor(texto):
    """Número do XML aceitando vírgula ou ponto: '140.00', '140,00',
    '1.234,56'. Retorna Decimal (conta exata, sem erro de float) ou None."""
    s = (texto or "").strip().replace(" ", "")
    if not s:
        return None
    try:
        if "," in s:  # vírgula decimal; ponto é milhar
            return Decimal(s.replace(".", "").replace(",", "."))
        return Decimal(s)
    except InvalidOperation:
        return None


def casas_decimais(texto):
    """Quantidade de casas decimais como o valor está escrito no XML
    ('95.005' -> 3, '140,00' -> 2, '95' -> 0)."""
    s = (texto or "").strip().replace(" ", "")
    if "," in s:
        return len(s.rsplit(",", 1)[1].rstrip("+-")) if s.rsplit(",", 1)[1].isdigit() else 0
    if "." in s and s.rsplit(".", 1)[1].isdigit():
        return len(s.rsplit(".", 1)[1])
    return 0


def arredondar2(valor):
    """Arredonda para 2 casas, comercial (half-up): 95.005 -> 95.01."""
    return valor.quantize(CENTAVO, rounding=ROUND_HALF_UP)


def fmt_valor_xml(valor):
    """Valor como vai escrito no XML: ponto decimal, 2 casas ('95.01')."""
    return f"{arredondar2(valor):.2f}"


def fmt_brl(valor):
    if valor is None:
        return "—"
    valor = arredondar2(Decimal(valor))
    sinal = "-" if valor < 0 else ""
    inteiro, centavos = f"{abs(valor):,.2f}".split(".")
    return f"{sinal}R$ {inteiro.replace(',', '.')},{centavos}"


def _filho(elemento, nome):
    for f in elemento:
        if local(f.tag) == nome:
            return f
    return None



# codigoDespesa (tabela 25) -> componente do bloco valorTotal da guia
DESPESA_COMPONENTE = {
    "01": "valorGasesMedicinais", "02": "valorMedicamentos",
    "03": "valorMateriais", "05": "valorDiarias",
    "07": "valorTaxasAlugueis", "08": "valorOPME",
}
COMPONENTE_ROTULO = {
    "valorProcedimentos": "procedimentos", "valorDiarias": "diárias",
    "valorTaxasAlugueis": "taxas/aluguéis", "valorMateriais": "materiais",
    "valorMedicamentos": "medicamentos", "valorOPME": "OPME",
    "valorGasesMedicinais": "gases medicinais",
}


def componentes_esperados(guia):
    """Soma real de cada componente do valorTotal: procedimentos
    executados + despesas agrupadas pelo codigoDespesa. É a conferência
    que faltava: valorTaxasAlugueis zerado com despesa de taxa na guia
    passava, porque o total batia com os componentes errados."""
    esperado = {c: Decimal("0") for c in COMPONENTE_ROTULO}
    for proc in guia.iter():
        if local(proc.tag) != "procedimentoExecutado":
            continue
        total = _filho(proc, "valorTotal")
        valor = parse_valor(total.text) if total is not None else None
        if valor is not None:
            esperado["valorProcedimentos"] += valor
    for desp in guia.iter():
        if local(desp.tag) != "despesa":
            continue
        codigo_el = _filho(desp, "codigoDespesa")
        codigo = (codigo_el.text or "").strip() if codigo_el is not None else ""
        componente = DESPESA_COMPONENTE.get(codigo)
        if not componente:
            continue
        serv = _filho(desp, "servicosExecutados")
        total = _filho(serv, "valorTotal") if serv is not None else None
        valor = parse_valor(total.text) if total is not None else None
        if valor is not None:
            esperado[componente] += valor
    return esperado

def somar_valores(root):
    """Soma os valores das guias e lê o total informado, sem somar duas vezes.

    Regra por guia (campos conferidos nos XMLs reais de consulta e SP/SADT):
    1. Se a guia tem bloco valorTotal com componentes (SP/SADT:
       valorProcedimentos, valorDiarias, valorTaxasAlugueis, valorMateriais,
       valorMedicamentos, valorOPME, valorGasesMedicinais etc.), a soma da
       guia é a soma desses componentes — valorProcedimentos já representa
       os procedimentos, então os itens executados NÃO entram de novo
       (senão contaria duas vezes e materiais/medicamentos ficariam fora).
    2. Senão, se a guia tem valorProcedimento (consulta), soma esses valores.
    3. Senão, se tem procedimentoExecutado, soma cada item pelo valorTotal
       do item; sem valorTotal, usa valorUnitario × quantidadeExecutada
       (quantidade ausente = 1).
    4. Senão, usa o valorTotalGeral da guia (ou valorTotal numérico).
    O valorTotalGeral da guia NÃO entra na soma quando há itens: ele é o
    "valor informado" da guia, usado só para conferir contra a soma.
    Retorna dict com somado, informado (None se o arquivo não informa
    total), guias divergentes e a soma/informado de cada guia."""
    guias = [e for e in root.iter() if local(e.tag) in TIPOS_GUIA]
    detalhe = []
    for guia in guias:
        # Bloco valorTotal (SP/SADT): soma dos componentes, sem o
        # valorTotalGeral (esse é o informado, conferido contra a soma)
        itens = []
        bloco = _filho(guia, "valorTotal")
        if bloco is not None and len(bloco):
            for comp in bloco:
                if local(comp.tag) == "valorTotalGeral" or len(comp):
                    continue
                valor = parse_valor(comp.text)
                if valor is not None:
                    itens.append(valor)
        if not itens:
            itens = [parse_valor(e.text) for e in guia.iter()
                     if local(e.tag) == "valorProcedimento"]
            itens = [v for v in itens if v is not None]
        if not itens:
            for proc in guia.iter():
                if local(proc.tag) != "procedimentoExecutado":
                    continue
                total_item = _filho(proc, "valorTotal")
                valor = parse_valor(total_item.text) if total_item is not None else None
                if valor is None:
                    unitario = _filho(proc, "valorUnitario")
                    qtd_el = _filho(proc, "quantidadeExecutada")
                    unitario = parse_valor(unitario.text) if unitario is not None else None
                    qtd = parse_valor(qtd_el.text) if qtd_el is not None else None
                    valor = unitario * (qtd if qtd is not None else 1) \
                        if unitario is not None else None
                if valor is not None:
                    itens.append(valor)
        informado_el = None
        for e in guia.iter():
            if local(e.tag) == "valorTotalGeral" and parse_valor(e.text) is not None:
                informado_el = e
                break
        if informado_el is None:  # valorTotal numérico (folha, não o bloco SP/SADT
            # nem o valorTotal de um item procedimentoExecutado)
            pais = {f: p for p in guia.iter() for f in p}
            for e in guia.iter():
                if local(e.tag) == "valorTotal" and len(e) == 0 \
                        and parse_valor(e.text) is not None \
                        and local(pais[e].tag) != "procedimentoExecutado":
                    informado_el = e
                    break
        informado = parse_valor(informado_el.text) if informado_el is not None else None
        somado = sum(itens, Decimal("0")) if itens else (informado or Decimal("0"))
        diferenca = (informado - somado) if informado is not None else None
        detalhe.append({"somado": somado, "informado": informado,
                        "diferenca": diferenca,
                        # aproximação: até 1 centavo de diferença na guia
                        "aproximacao": bool(diferenca) and abs(diferenca) <= CENTAVO,
                        "campo_informado": local(informado_el.tag) if informado_el is not None else None,
                        "tem_itens": bool(itens)})
    informados = [d["informado"] for d in detalhe if d["informado"] is not None]
    return {
        "somado": sum((d["somado"] for d in detalhe), Decimal("0")),
        "informado": sum(informados, Decimal("0")) if informados else None,
        "divergentes": [d for d in detalhe
                        if d["informado"] is not None and d["tem_itens"]
                        and d["diferenca"] != 0],
        "detalhe": detalhe,
    }


def resumo_arquivo(root, nome="", tamanho=0):
    guias_por_tipo = {}
    for tag, rotulo in TIPOS_GUIA.items():
        qtd = len(find_all(root, tag))
        if qtd:
            guias_por_tipo[rotulo] = qtd
    valores = somar_valores(root)
    hash_atual = texto_de(root, "hash")
    hash_calculado = calcular_hash(root)
    hash_confere = bool(hash_atual) and hash_atual.upper() == hash_calculado
    prestador = texto_de(root, "codigoPrestadorNaOperadora")
    if not prestador:  # origem pode trazer CNPJ/CPF direto
        for origem in find_all(root, "origem"):
            prestador = texto_de(origem, "CNPJ", "CPF", "codigoPrestadorNaOperadora")
            if prestador:
                break
    return {
        "nome": nome or "(sem nome)",
        "tamanho": tamanho,
        "versao": texto_de(root, "versaoPadrao", "Padrao") or "(não informada)",
        "tipo_transacao": texto_de(root, "tipoTransacao") or "(não informado)",
        "hash": hash_atual or "(sem hash)",
        "hash_calculado": hash_calculado,
        "hash_confere": hash_confere,
        "hash_status": "✓ confere" if hash_confere else "✗ divergente",
        "prestador": prestador or "(não informado)",
        "operadora": texto_de(root, "registroANS") or "(não informada)",
        "numero_lote": texto_de(root, "numeroLote") or "(não informado)",
        "tipo_guia": ", ".join(f"{k} ({v})" for k, v in guias_por_tipo.items()) or "(nenhuma guia)",
        "qtd_guias": sum(guias_por_tipo.values()),
        "valor_somado": valores["somado"],
        "valor_informado": valores["informado"],
        "valor_diferenca": (valores["informado"] - valores["somado"]
                            if valores["informado"] is not None else None),
        "valor_total": valores["somado"],
    }


def _explicacao_padrao(campo, nivel):
    """Explicação simples de obrigatório/opcional para os erros que não
    trazem explicação própria (estruturais trazem a deles, vinda do
    esquema oficial da versão)."""
    if not campo:
        return ""
    if campo in CAMPOS_OBRIGATORIOS:
        return (f"O campo {campo} é OBRIGATÓRIO: ele precisa estar no "
                "arquivo e preenchido. Faltando ou em branco, o arquivo "
                "é recusado; por isso o conserto é inserir/preencher, "
                "nunca excluir a linha.")
    if campo in CAMPOS_OPCIONAIS:
        return (f"O campo {campo} é OPCIONAL: ele pode não estar no "
                "arquivo sem dar erro. Só vira aviso quando está presente "
                "e em branco — aí ou preenche, ou retira a linha.")
    if campo in DOMINIOS:
        return (f"O campo {campo} tem tabela de valores permitidos "
                f"({DOMINIOS[campo]['tabela']}): estando presente, o "
                "valor precisa ser um código válido da lista ao lado. "
                "Escolha na lista (pode pesquisar) que o campo é "
                "preenchido na linha certa.")
    return ""


def problema(nivel, mensagem, acao=None, rotulo_acao="", busca="", linha=None,
             categoria=None, campo=None, ocorrencia=None, orientacao="",
             consertos=None, dominio_valores=None, dominio_titulo="",
             dominio_acao=None, explicacao=""):
    # campo/ocorrencia: ligam a mensagem ao painel de tabela de domínio
    # (embaixo à direita) e à ocorrência certa do campo no XML.
    # consertos: [(rótulo, ação)] botões de conserto no painel (erro
    # estrutural: remover / substituir / inserir). dominio_valores:
    # lista [(código, descrição)] para o painel quando o campo não está
    # em DOMINIOS (enumeração do XSD); dominio_acao: ação com {valor}
    # para preencher/inserir com o valor escolhido na lista.
    return {"nivel": nivel, "mensagem": mensagem, "acao": acao,
            "rotulo_acao": rotulo_acao, "busca": busca, "linha": linha,
            "categoria": categoria, "campo": campo,
            "ocorrencia": ocorrencia, "orientacao": orientacao,
            "consertos": consertos or [],
            "dominio_valores": dominio_valores,
            "dominio_titulo": dominio_titulo,
            "dominio_acao": dominio_acao,
            # explicacao: em linguagem simples, se o campo é obrigatório
            # ou opcional nesta versão, por que deu erro e o que cada
            # conserto faz (20/12/2026 — ele mesmo ficou confuso
            # se tipoIdent era obrigatório; imagina outras pessoas).
            "explicacao": explicacao or _explicacao_padrao(campo, nivel)}


def sem_acento(texto):
    """Minúsculas sem acento, para a busca na tabela de domínio
    (digitar "pediatra" acha "Médico Pediatra")."""
    return "".join(c for c in unicodedata.normalize("NFD", str(texto).lower())
                   if unicodedata.category(c) != "Mn")


def buscar_dominio(campo, termo=""):
    """Valores da tabela de domínio do campo filtrados pelo termo
    (código ou descrição, sem acento/caixa). Retorna [(código, descrição)]."""
    valores = DOMINIOS.get(campo, {}).get("valores", {})
    termo = sem_acento(termo).strip()
    if not termo:
        return list(valores.items())
    return [(c, d) for c, d in valores.items()
            if termo in sem_acento(c) or termo in sem_acento(d)]


def ordenar_problemas(problemas):
    """Ordena a lista de mensagens para a linha de verificação.

    Erros primeiro (na ordem em que foram detectados), depois avisos e
    mensagens informativas; as críticas de hash ficam SEMPRE por último,
    mesmo sendo erro, porque o hash é o último item a mexer: qualquer
    outra correção muda o conteúdo e exige recalcular o hash no fim
    (19/12/2026). A ordenação é estável, então a ordem atual é
    preservada dentro de cada grupo, e se houver mais de uma mensagem
    de hash todas vão para o fim. O nível não muda: hash continua
    contando como erro no selo.
    """
    prioridade = {"erro": 0, "aviso": 1, "info": 2}
    return sorted(
        problemas,
        key=lambda pr: 3 if pr.get("categoria") == "hash"
        else prioridade.get(pr["nivel"], 2))


def linha_de(texto, padrao):
    """Linha (1-based) da primeira ocorrência do regex, ou None."""
    m = re.search(padrao, texto)
    return texto.count("\n", 0, m.start()) + 1 if m else None


def linha_campo(texto, campo):
    return linha_de(texto, r"<(?:\w+:)?" + re.escape(campo) + r"(?:\s[^>]*)?>")


def linha_dados_sem_regime(texto):
    """Linha do primeiro dadosAtendimento sem regimeAtendimento dentro dele."""
    for m in re.finditer(r"<(?:\w+:)?dadosAtendimento(?:\s[^>]*)?>", texto):
        fim = texto.find("dadosAtendimento>", m.end())
        trecho = texto[m.end():fim if fim != -1 else m.end() + 2000]
        if "regimeAtendimento" not in trecho:
            return texto.count("\n", 0, m.start()) + 1
    return linha_campo(texto, "dadosAtendimento")


def _detalhe_ocorrencias(texto, root, campo, valor):
    """[(ocorrencia, linha, guia)] das ocorrências campo=valor, para a
    crítica agrupada mostrar quantas são e onde estão (linha/guia)."""
    pais = {id(f): pai for pai in root.iter() for f in pai}
    linhas = [texto.count("\n", 0, m.start()) + 1 for m in re.finditer(
        r"<(?:\w+:)?" + re.escape(campo) + r"(?:\s[^>]*)?>", texto)]
    detalhe = []
    for i, e in enumerate(find_all(root, campo)):
        if (e.text or "").strip() != valor:
            continue
        guia, atual = "", e
        while atual is not None:
            if local(atual.tag) in TIPOS_GUIA:
                guia = texto_de(atual, "numeroGuiaPrestador") or ""
                break
            atual = pais.get(id(atual))
        detalhe.append((i, linhas[i] if i < len(linhas) else None, guia))
    return detalhe


def _texto_detalhe_ocorrencias(detalhe, limite=8):
    partes = []
    for _oc, linha, guia in detalhe[:limite]:
        partes.append((f"guia {guia}, " if guia else "") +
                      (f"linha {linha}" if linha else "linha ?"))
    if len(detalhe) > limite:
        partes.append(f"e mais {len(detalhe) - limite}")
    return "; ".join(partes)


def _oferecer_alterar_todos(problemas, texto, root):
    """Erro de domínio com equivalência conhecida repetido igual (mesmo
    campo + mesmo valor errado + mesmo valor certo, ex. conselho 6->06
    em várias guias): oferece 'Alterar todos' no painel, mantendo o
    conserto de uma ocorrência só. Não entra onde o valor certo depende
    de escolha (CBOS vazio etc.): esses não têm ação preencher_campo
    com valor certo conhecido."""
    grupos = {}
    for pr in problemas:
        acao = pr.get("acao") or ""
        if not acao.startswith("preencher_campo:"):
            continue
        try:
            _a, campo, ocorrencia, certo = acao.split(":", 3)
            ocorrencia = int(ocorrencia)
        except ValueError:
            continue
        todos = find_all(root, campo)
        if ocorrencia >= len(todos):
            continue
        errado = (todos[ocorrencia].text or "").strip()
        if not errado or errado == certo:
            continue
        grupos.setdefault((campo, errado, certo), []).append(pr)
    for (campo, errado, certo), prs in grupos.items():
        if len(prs) < 2:
            continue
        acao_todos = f"trocar_codigo:{campo}:{errado}:{certo}"
        for pr in prs:
            consertos = [(r, a) for r, a in pr.get("consertos") or []
                         if a != acao_todos]
            if not any(a == pr["acao"] for _r, a in consertos):
                consertos.append((f"Alterar só esta ocorrência para {certo}",
                                  pr["acao"]))
            pr["consertos"] = [(
                f"Alterar todos para {certo} ({len(prs)} ocorrências)",
                acao_todos)] + consertos
            pr["orientacao"] = (
                f"{campo} {errado} aparece {len(prs)}x e o valor certo é "
                f"sempre {certo}: 'Alterar todos' troca todas de uma vez; "
                "ou altere só esta ocorrência / escolha outro valor na "
                "lista. Hash recalculado por último.")
    return problemas


def analisar(texto, versao_destino="4.03.00", nome="", tamanho=0,
             versao_validacao=None):
    """Retorna (resumo|None, [problemas]). Não altera o texto.

    Valida primeiro na versão apresentada pelo arquivo (20/12/2026): arquivo 3.03.01 é criticado como 3.03.01 — versaoPadrao
    é o nome certo nela, tipoAtendimento 05 é válido nela e campo que só
    existe na 4 não é erro nela. versao_validacao força outra versão
    (usado depois de converter). Versão ausente/desconhecida: valida na
    de destino e diz isso. Diferença de versão não é erro: é informação
    com a ação de converter."""
    problemas = []
    try:
        root = ET.fromstring(texto.encode("iso-8859-1", "replace"))
    except ET.ParseError as e:
        linha, coluna = getattr(e, "position", (None, None))
        problemas.append(problema(
            "erro",
            f"XML inválido: {e.msg if hasattr(e, 'msg') else e}"
            + (f" (linha {linha}, coluna {coluna})" if linha else "")
            + ". Corrija no editor e clique em 'Recalcular erros'.",
            linha=linha))
        return None, problemas

    # PREENCHER é marca nossa de campo inserido para completar: nunca
    # pode passar como válido (ex.: codigoProcedimento PREENCHER).
    linhas_preencher = [i + 1 for i, ln in enumerate(texto.splitlines())
                        if ">PREENCHER<" in ln]
    for indice_pre, e in enumerate(
            e for e in root.iter()
            if (e.text or "").strip() == "PREENCHER"):
        linha_pre = (linhas_preencher[indice_pre]
                     if indice_pre < len(linhas_preencher) else None)
        problemas.append(problema(
            "erro",
            f"O campo {local(e.tag)} está com 'PREENCHER': falta "
            "digitar o valor real. Clique na mensagem para ir à "
            "linha, digite o código/valor certo e recalcule.",
            None, "", local(e.tag),
            linha=linha_pre,
            campo=local(e.tag)))
    resumo = resumo_arquivo(root, nome, tamanho or len(texto.encode("iso-8859-1", "replace")))
    versao_arquivo = texto_de(root, "versaoPadrao", "Padrao")
    versao_conhecida = bool(versao_arquivo and
                            re.fullmatch(r"\d+\.\d+\.\d+", versao_arquivo))
    if versao_validacao:
        versao_validando = versao_validacao
    elif versao_conhecida:
        versao_validando = versao_arquivo
    else:
        versao_validando = versao_destino
    resumo["versao_validacao"] = versao_validando
    resumo["versao_destino"] = versao_destino
    destino_403 = versao_validando >= "4.03"
    # Na linha 4.x o elemento da versão chama-se "Padrao"; na 3.x, "versaoPadrao"
    # (confirmado nos arquivos reais 4.01/4.03: <ans:Padrao>4.03.00</ans:Padrao>).
    # Nos XSD oficiais de todas as versões (3.03.01 a 4.03.00) o elemento
    # chama-se Padrao; versaoPadrao é nome errado sempre.
    nome_versao_certo = "Padrao"
    nome_versao_errado = "versaoPadrao"

    # Versão. O nome do elemento (versaoPadrao na 3.x, Padrao na 4.x) NÃO
    # gera erro clicável: analisar_com_normalizacao() renomeia
    # automaticamente antes da análise e registra uma mensagem
    # informativa (regra do programa: "perde tempo para algo que será
    # feito com certeza").
    versao = versao_arquivo
    if not versao:
        problemas.append(problema(
            "erro", f"Falta a versão do padrão ({nome_versao_certo}) no cabeçalho; "
                    f"sem ela, a validação foi feita na versão de destino "
                    f"{versao_destino}. Escolha a versão na tabela ao lado ou "
                    f"insira {versao_destino}.",
            "inserir_versao", f"Inserir {nome_versao_certo} {versao_destino}",
            "cabecalho", campo="versaoPadrao",
            linha=linha_de(texto, r"</(?:\w+:)?cabecalho>") or linha_campo(texto, "cabecalho"),
            orientacao="Escolha a versão do padrão na lista ao lado: a linha "
                       "é inserida no cabeçalho e o arquivo passa a ser "
                       "validado nessa versão."))
    elif not versao_conhecida:
        problemas.append(problema(
            "aviso",
            f"Versão do arquivo ({versao}) não reconhecida; a validação foi "
            f"feita na versão de destino {versao_destino}.",
            "converter", f"Converter para {versao_destino}", versao,
            campo="versaoPadrao",
            linha=linha_campo(texto, "versaoPadrao") or linha_campo(texto, "Padrao"),
            orientacao="Confira a versão escrita no cabeçalho; se estiver "
                       "certa, converta para a versão de destino."))
    elif versao != versao_destino:
        problemas.append(problema(
            "info",
            f"Arquivo na versão {versao}: validando primeiro nessa versão. "
            f"Diferença para o destino {versao_destino} não é erro — converta "
            "quando quiser e ele revalida na versão nova.",
            "converter", f"Converter para {versao_destino}", versao,
            campo="versaoPadrao",
            linha=linha_campo(texto, "versaoPadrao") or linha_campo(texto, "Padrao"),
            orientacao="Nada a corrigir aqui: primeiro veja se o arquivo está "
                       f"certo na versão {versao}. Para passar para "
                       f"{versao_destino}, use 'Converter para a versão'."))

    # Validação estrutural contra o XSD oficial da versão apresentada
    # (elemento não esperado, conteúdo incompleto, enumeração/formato).
    # Quando ela roda, os blocos antigos equivalentes (nomeBeneficiario/
    # nomeContratado na 4.03, regime faltante, nomeContratadoSolicitante
    # e cabecalhoGuia) não duplicam: o XSD é a autoridade e o erro
    # estrutural já vem com linha, esperado e conserto.
    estrutural = versao_validando in _xsd()
    if estrutural:
        problemas.extend(validar_estrutural(texto, root, versao_validando))

    # Campos que não existem na 4.03 (só sem XSD embutido da versão)
    if destino_403 and not estrutural:
        for campo in ("nomeBeneficiario", "nomeContratado"):
            qtd = len(find_all(root, campo))
            if qtd:
                problemas.append(problema(
                    "erro",
                    f"{campo} aparece {qtd}x, mas não existe na versão {versao_validando}. "
                    "Esperado: campo removido (a correção remove todas as ocorrências).",
                    f"remover:{campo}", f"Remover {campo}", campo,
                    linha=linha_campo(texto, campo)))
        # regimeAtendimento obrigatório nos dadosAtendimento
        sem_regime = [da for da in find_all(root, "dadosAtendimento")
                      if not any(local(f.tag) == "regimeAtendimento" for f in da)]
        if sem_regime:
            problemas.append(problema(
                "erro",
                f"Falta regimeAtendimento em {len(sem_regime)} guia(s) "
                f"(obrigatório na {versao_validando}). Escolha o regime na "
                "tabela ao lado (01 ambulatorial, 03 internação...) que a "
                "linha é inserida já preenchida; 'Corrigir selecionado' "
                "insere 01 = ambulatorial.",
                "inserir_regime", "Inserir regimeAtendimento=01", "dadosAtendimento",
                linha=linha_dados_sem_regime(texto), campo="regimeAtendimento"))

    # Códigos que não existem mais na versão 4 (mapeamentos confirmados)
    if versao_validando.startswith("4."):
        for campo, mapa in MAPEAMENTOS_CODIGO_4X.items():
            for antigo, novo in mapa.items():
                detalhe = _detalhe_ocorrencias(texto, root, campo, antigo)
                if detalhe:
                    n = len(detalhe)
                    consertos = [(
                        f"Alterar todos para {novo} ({n} "
                        + ("ocorrência)" if n == 1 else "ocorrências)"),
                        f"trocar_codigo:{campo}:{antigo}:{novo}")]
                    if n > 1:
                        consertos.append((
                            f"Alterar só esta ocorrência para {novo}",
                            f"preencher_campo:{campo}:{detalhe[0][0]}:{novo}"))
                    problemas.append(problema(
                        "erro",
                        f"{campo} está com o código {antigo} em {n} "
                        f"ocorrência(s) ({_texto_detalhe_ocorrencias(detalhe)}), "
                        f"mas esse código não existe na versão "
                        f"{versao_validando}; o equivalente certo é {novo}.",
                        f"trocar_codigo:{campo}:{antigo}:{novo}",
                        f"Alterar todos para {novo}",
                        campo,
                        linha=detalhe[0][1],
                        campo=campo, ocorrencia=detalhe[0][0],
                        consertos=consertos,
                        orientacao=(
                            f"O código {antigo} de {campo} não existe na "
                            f"versão {versao_validando}; o equivalente certo "
                            f"é {novo}. São {n} ocorrência(s) no arquivo: "
                            f"'Alterar todos para {novo}' troca todas de "
                            "uma vez, ou altere só esta ocorrência / "
                            "escolha outro número na lista abaixo. Hash "
                            "recalculado por último.")))


    # Lista de conformidade: valor fora da tabela de domínio do campo é
    # ERRO (ex.: CBOS que não existe = "CBOS inválido"). Campo vazio não
    # entra aqui (já tem a crítica de obrigatoriedade) e código extinto
    # com equivalente conhecido (tipoAtendimento 05) já foi criticado
    # acima com correção — não duplica. Código numérico é comparado sem
    # o zero à esquerda (conselhoProfissional 6 = 06 CRM, como no Amil),
    # exceto CBOS, que tem que ter exatamente 6 dígitos.
    for campo, dominio in DOMINIOS.items():
        validos = dominio["valores"]
        grupos = {}
        for e in find_all(root, campo):
            valor = (e.text or "").strip()
            if not valor:
                continue
            if versao_validando.startswith("4.") and valor in \
                    MAPEAMENTOS_CODIGO_4X.get(campo, {}):
                continue
            if campo == "CBOS":
                conforme = bool(re.fullmatch(r"\d{6}", valor)) and valor in validos
            elif valor in validos:
                conforme = True
            elif valor.isdigit() and any(
                    v.isdigit() and int(v) == int(valor) for v in validos):
                # mesmo código sem o zero à esquerda (conselhoProfissional
                # 6 em vez de 06): a enumeração do XSD não aceita — erro
                # de formato com correção de um clique (20/12/2026)
                correto = next(v for v in validos
                               if v.isdigit() and int(v) == int(valor))
                todas = find_all(root, campo)
                ocorrencia = next((i for i, e in enumerate(todas)
                                   if (e.text or "").strip() == valor), 0)
                problemas.append(problema(
                    "erro",
                    f"O campo {campo} está com o valor {valor}, que viola a "
                    f"enumeração da tabela de domínio ({dominio['tabela']}): "
                    f"falta o zero à esquerda, o esperado é {correto} "
                    f"({validos[correto]}).",
                    f"preencher_campo:{campo}:{ocorrencia}:{correto}",
                    f"Corrigir para {correto}", campo,
                    linha=linha_de(texto, r"<(?:\w+:)?" + re.escape(campo)
                                   + r"(?:\s[^>]*)?>\s*" + re.escape(valor)
                                   + r"\s*<") or linha_campo(texto, campo),
                    campo=campo, ocorrencia=ocorrencia))
                continue
            else:
                conforme = False
            if not conforme:
                grupos.setdefault(valor, 0)
                grupos[valor] += 1
        for valor, qtd in grupos.items():
            if len(validos) > 20:
                lista = (f"os {len(validos)} códigos da {dominio['tabela']} "
                         f"(ex.: " + ", ".join(
                             f"{c} {d}" for c, d in list(validos.items())[:3])
                         + ", ...)")
            else:
                lista = ", ".join(f"{c} {d}" for c, d in validos.items())
            rotulo = "CBOS inválido: " if campo == "CBOS" else ""
            todas = find_all(root, campo)
            ocorrencia = next((i for i, e in enumerate(todas)
                               if (e.text or "").strip() == valor), 0)
            problemas.append(problema(
                "erro",
                f"{rotulo}o campo {campo} está com o valor {valor} "
                f"({qtd} ocorrência(s)), que não existe na tabela de "
                f"domínio ({dominio['tabela']}). Valores válidos: {lista}. "
                "Escolha o valor certo na tabela ao lado (pesquise por "
                "código ou descrição) que o campo é preenchido na linha "
                "certa; só você sabe o código certo.",
                None, "", campo,
                linha=linha_de(texto, r"<(?:\w+:)?" + re.escape(campo)
                               + r"(?:\s[^>]*)?>\s*" + re.escape(valor)
                               + r"\s*<") or linha_campo(texto, campo),
                campo=campo, ocorrencia=ocorrencia))

    # sequencialItem faltante/repetido/fora de ordem NÃO é erro aqui:
    # analisar_com_normalizacao() corrige automaticamente antes de
    # analisar (ao abrir e ao converter) e registra como informação,
    # só para a pessoa saber que o arquivo tinha o problema (# 20/12/2026). A validação estrutural também já recebe o texto
    # corrigido, então não acusa "bloco incompleto" desse campo.

    # Hash
    hashes = find_all(root, "hash")
    calculado = calcular_hash(root)
    if not hashes:
        problemas.append(problema(
            "erro", f"Falta o hash no epílogo do arquivo. Valor esperado (calculado): {calculado}.",
            "inserir_hash", "Inserir e calcular hash", "epilogo",
            linha=linha_campo(texto, "epilogo")
            or linha_de(texto, r"</(?:\w+:)?mensagemTISS>"),
            categoria="hash"))
    elif (hashes[0].text or "").strip().upper() != calculado:
        problemas.append(problema(
            "erro",
            f"Hash do arquivo ({(hashes[0].text or '').strip() or 'vazio'}) não confere. "
            f"Valor esperado (calculado): {calculado}.",
            "recalcular_hash", "Recalcular hash", "hash",
            linha=linha_campo(texto, "hash"), categoria="hash"))

    # Campos obrigatórios conhecidos do cabeçalho
    obrigatorios = [
        ("tipoTransacao", "tipo de transação", "inserir_campo:tipoTransacao",
         "valor esperado para lote de guias: ENVIO_LOTE_GUIAS"),
        ("sequencialTransacao", "sequencial da transação", "inserir_campo:sequencialTransacao",
         "formato esperado: número inteiro, ex.: 1"),
        ("dataRegistroTransacao", "data de registro da transação", "inserir_campo:dataRegistroTransacao",
         "formato esperado: AAAA-MM-DD, ex.: 2026-12-18"),
        ("horaRegistroTransacao", "hora de registro da transação", "inserir_campo:horaRegistroTransacao",
         "formato esperado: HH:MM:SS, ex.: 14:30:00"),
        ("registroANS", "registro ANS da operadora (destino)", "inserir_campo:registroANS",
         "formato esperado: somente números, o registro ANS da operadora"),
    ]
    for campo, rotulo, acao, esperado in obrigatorios:
        elementos = find_all(root, campo)
        if not elementos:
            problemas.append(problema(
                "erro", f"Falta {rotulo} ({campo}); {esperado}.",
                acao, "Inserir campo para preencher" if acao else "", "cabecalho",
                linha=linha_campo(texto, "identificacaoTransacao")
                or linha_campo(texto, "cabecalho"), campo=campo,
                orientacao=f"Clique em 'Corrigir selecionado': a linha {campo} "
                           "é inserida no lugar certo do cabeçalho para "
                           f"preencher ({esperado})."))
        elif not (elementos[0].text or "").strip():
            problemas.append(problema(
                "erro", f"O campo {campo} ({rotulo}) está vazio; {esperado}. Preencha no editor.",
                None, "", campo, linha=linha_campo(texto, campo), campo=campo,
                orientacao=f"Preencha {campo} direto no editor ({esperado}) "
                           "e clique em 'Recalcular erros'."))

    # Formatos simples de data/hora
    data = texto_de(root, "dataRegistroTransacao")
    if data and not re.fullmatch(r"\d{4}-\d{2}-\d{2}", data):
        if re.fullmatch(r"\d{2}/\d{2}/\d{4}", data):
            dia, mes, ano = data.split("/")
            problemas.append(problema(
                "erro", f"dataRegistroTransacao está como {data}; formato esperado: "
                        f"AAAA-MM-DD, ou seja, {ano}-{mes}-{dia}.",
                "corrigir_data", "Converter para AAAA-MM-DD", data,
                linha=linha_campo(texto, "dataRegistroTransacao")))
        else:
            problemas.append(problema(
                "aviso", f"dataRegistroTransacao ({data}) não está no formato esperado "
                         "AAAA-MM-DD (ex.: 2026-12-18).",
                None, "", data, linha=linha_campo(texto, "dataRegistroTransacao")))
    hora = texto_de(root, "horaRegistroTransacao")
    if hora and not re.fullmatch(r"\d{2}:\d{2}(:\d{2})?", hora):
        problemas.append(problema(
            "aviso", f"horaRegistroTransacao ({hora}) não está no formato esperado "
                     "HH:MM:SS (ex.: 14:30:00).",
            None, "", hora, linha=linha_campo(texto, "horaRegistroTransacao")))

    # Aproximação de valores: valor monetário com mais de 2 casas decimais
    # (ex.: 95.005) tem que ser corrigido para 2 casas (half-up). Agrupa
    # ocorrências iguais (mesmo campo e mesmo valor escrito) numa crítica só.
    grupos_valor = {}
    for e in root.iter():
        campo = local(e.tag)
        if len(e) or not campo.startswith("valor"):
            continue
        escrito = (e.text or "").strip()
        valor = parse_valor(escrito)
        if valor is None or casas_decimais(escrito) <= 2:
            continue
        grupos_valor.setdefault((campo, escrito), []).append(valor)
    for (campo, escrito), valores_grupo in grupos_valor.items():
        corrigido = arredondar2(valores_grupo[0])
        problemas.append(problema(
            "erro",
            f"O campo {campo} está com o valor {escrito} "
            f"({len(valores_grupo)} ocorrência(s)), com mais de 2 casas "
            f"decimais — aproximação de valor. Valor esperado com 2 casas: "
            f"{fmt_valor_xml(corrigido)} ({fmt_brl(corrigido)}, arredondamento "
            "comercial). A correção arredonda todas essas ocorrências e "
            "recalcula o hash.",
            f"arredondar_valor:{campo}:{escrito}",
            f"Arredondar para 2 casas: {escrito} → {fmt_valor_xml(corrigido)}",
            campo,
            linha=linha_de(texto, r"<(?:\w+:)?" + re.escape(campo)
                           + r"(?:\s[^>]*)?>\s*" + re.escape(escrito) + r"\s*<")))

    # Item executado: valorUnitario × quantidadeExecutada (×
    # reducaoAcrescimo, quando presente e diferente de 1) tem que bater
    # com o valorTotal do item. Diferença de até 1 centavo é aproximação,
    # com correção; maior é erro para conferir na mão.
    for indice_item, proc in enumerate(
            e for e in root.iter() if local(e.tag) == "procedimentoExecutado"):
        unit_el = _filho(proc, "valorUnitario")
        total_el = _filho(proc, "valorTotal")
        if unit_el is None or total_el is None or len(total_el):
            continue
        unitario = parse_valor(unit_el.text)
        total_item = parse_valor(total_el.text)
        if unitario is None or total_item is None:
            continue
        qtd_el = _filho(proc, "quantidadeExecutada")
        quantidade = parse_valor(qtd_el.text) if qtd_el is not None else None
        quantidade = quantidade if quantidade is not None else Decimal("1")
        fator_el = _filho(proc, "reducaoAcrescimo")
        fator = parse_valor(fator_el.text) if fator_el is not None else None
        fator = fator if fator is not None else Decimal("1")
        esperado = arredondar2(unitario * quantidade * fator)
        diferenca_item = total_item - esperado
        if diferenca_item == 0:
            continue
        conta = (f"valorUnitario {(unit_el.text or '').strip()} × quantidade "
                 f"{quantidade.normalize():f}"
                 + (f" × reducaoAcrescimo {fator.normalize():f}" if fator != 1 else "")
                 + f" = {fmt_brl(esperado)}")
        linha_item = linha_de(
            texto, r"<(?:\w+:)?valorTotal(?:\s[^>]*)?>\s*"
            + re.escape((total_el.text or "").strip()) + r"\s*<")
        if abs(diferenca_item) <= CENTAVO:
            problemas.append(problema(
                "erro",
                f"Item executado com aproximação de valor: {conta}, mas o "
                f"valorTotal do item está {fmt_brl(total_item)} "
                f"(diferença de {fmt_brl(diferenca_item)}). A correção ajusta "
                "o valorTotal do item para o produto arredondado a 2 casas "
                "e recalcula o hash.",
                f"ajustar_valor_item:{indice_item}",
                f"Ajustar valorTotal do item para {fmt_valor_xml(esperado)}",
                "valorTotal", linha=linha_item))
        else:
            problemas.append(problema(
                "erro",
                f"Item executado não confere: {conta}, mas o valorTotal do "
                f"item está {fmt_brl(total_item)} (diferença de "
                f"{fmt_brl(diferenca_item)}, mais que 1 centavo — não é só "
                "aproximação). Confira unitário, quantidade e total no "
                "editor; sem correção automática.",
                None, "", "valorTotal", linha=linha_item))

    # Componentes do valorTotal × itens reais da guia (procedimentos e
    # despesas por codigoDespesa): pega componente zerado/errado mesmo
    # quando o valorTotalGeral bate com os componentes.
    for guia in [e for e in root.iter() if local(e.tag) in TIPOS_GUIA]:
        bloco = _filho(guia, "valorTotal")
        if bloco is None or not len(bloco):
            continue
        esperado_comp = componentes_esperados(guia)
        numero_guia = texto_de(guia, "numeroGuiaPrestador") or "?"
        for comp in bloco:
            campo_comp = local(comp.tag)
            if campo_comp not in COMPONENTE_ROTULO:
                continue
            informado_comp = parse_valor(comp.text)
            if informado_comp is None:
                continue
            if informado_comp != esperado_comp[campo_comp]:
                problemas.append(problema(
                    "erro",
                    f"[Guia: {numero_guia}] O total de "
                    f"{COMPONENTE_ROTULO[campo_comp]} ({campo_comp}) está "
                    f"{fmt_brl(informado_comp)}, mas a soma dos itens da "
                    f"guia é {fmt_brl(esperado_comp[campo_comp])}. A "
                    "correção ajusta os componentes e o valorTotalGeral "
                    "para as somas reais e recalcula o hash.",
                    "ajustar_componentes_valor",
                    "Ajustar componentes para as somas reais",
                    campo_comp,
                    linha=linha_campo(texto, campo_comp)))
    # Valores: soma dos itens das guias × total informado no arquivo
    if resumo["qtd_guias"] == 0:
        problemas.append(problema("aviso", "Nenhuma guia encontrada no arquivo."))
    else:
        valores = somar_valores(root)
        somado, informado = valores["somado"], valores["informado"]
        linha_informado = linha_campo(texto, "valorTotalGeral") \
            or linha_campo(texto, "valorTotal")
        if informado is not None and valores["divergentes"]:
            diferenca = informado - somado
            zerado = " está zerado e" if informado == 0 and somado > 0 else ""
            # Aproximação: todas as guias divergentes diferem no máximo
            # 1 centavo cada (critério no topo do arquivo).
            so_aproximacao = all(d["aproximacao"] for d in valores["divergentes"])
            if so_aproximacao and not zerado:
                descricao = (f"diferença de aproximação/arredondamento de "
                             f"{fmt_brl(diferenca)} (até 1 centavo por guia)")
            else:
                descricao = f"diferença {fmt_brl(diferenca)}"
            problemas.append(problema(
                "erro",
                f"Valor total informado{zerado} não confere com a soma das guias: "
                f"informado {fmt_brl(informado)}, somado {fmt_brl(somado)}, "
                f"{descricao} "
                f"({len(valores['divergentes'])} guia(s) divergente(s)). "
                f"Valor esperado no total informado: {fmt_brl(somado)}"
                + (". A correção ajusta o total informado para a soma exata."
                   if so_aproximacao else "."),
                "ajustar_valor_total"
                if all(d["campo_informado"] == "valorTotalGeral"
                       for d in valores["divergentes"]) else None,
                "Ajustar valor total informado para a soma",
                "valorTotalGeral", linha=linha_informado))
        elif somado == 0:
            # Consulta não tem campo de valor total: sem valorTotalGeral e com
            # soma > 0 é o normal — só a somatória no resumo, sem aviso.
            # Soma zerada, porém, merece conferência.
            problemas.append(problema(
                "aviso", "A soma dos valores das guias é R$ 0,00. "
                         "Confira se está correto.",
                None, "", "valorTotal", linha=linha_informado))

    # Campos obrigatórios da guia com evidência nos arquivos reais:
    # cabecalhoGuia/registroANS e numeroGuiaPrestador (consulta e SP/SADT) e
    # dadosSolicitante/nomeContratadoSolicitante (21 guias SP/SADT do arquivo
    # real 4.01; fica ao lado de contratadoSolicitante, dentro de
    # dadosSolicitante). nomeContratadoExecutante não aparece em nenhum
    # arquivo real conhecido — sem crítica para não inventar regra.
    guia_sem_campo = set()
    for campo in (() if estrutural else ("registroANS", "numeroGuiaPrestador")):
        sem = [cg for cg in find_all(root, "cabecalhoGuia")
               if not any(local(f.tag) == campo and (f.text or "").strip() for f in cg)]
        if sem:
            guia_sem_campo.add(campo)
            problemas.append(problema(
                "erro",
                f"Falta {campo} no cabecalhoGuia de {len(sem)} guia(s) "
                "(campo presente em todas as guias dos arquivos reais). "
                "A correção insere o campo com 'PREENCHER' para você completar.",
                f"inserir_campo_guia:{campo}", f"Inserir {campo} para preencher",
                "cabecalhoGuia", linha=linha_campo(texto, "cabecalhoGuia"),
                campo=campo,
                orientacao=f"Clique em 'Corrigir selecionado': a linha {campo} "
                           "é inserida no cabecalhoGuia com PREENCHER e o "
                           "cursor fica nela para digitar o valor."))
    guias_sadt = [] if estrutural else find_all(root, "guiaSP-SADT")
    sem_nome_solicitante = 0
    for guia in guias_sadt:
        for ds in [e for e in guia.iter() if local(e.tag) == "dadosSolicitante"]:
            if not any(local(e.tag) == "nomeContratadoSolicitante"
                       and (e.text or "").strip() for e in ds.iter()):
                sem_nome_solicitante += 1
    if sem_nome_solicitante:
        problemas.append(problema(
            "erro",
            f"Falta nomeContratadoSolicitante em {sem_nome_solicitante} guia(s) SP/SADT "
            "(dentro de dadosSolicitante, ao lado de contratadoSolicitante — campo "
            "presente nas guias SP/SADT dos arquivos reais). A correção insere o "
            "campo com 'PREENCHER' para você completar com o nome do contratado.",
            "inserir_nome_solicitante", "Inserir nomeContratadoSolicitante",
            "contratadoSolicitante",
            linha=linha_de(texto, r"</(?:\w+:)?contratadoSolicitante>")
            or linha_campo(texto, "dadosSolicitante"),
            campo="nomeContratadoSolicitante",
            orientacao="Clique em 'Corrigir selecionado': a linha "
                       "nomeContratadoSolicitante é inserida em dadosSolicitante, "
                       "ao lado de contratadoSolicitante, com PREENCHER "
                       "selecionado para digitar o nome do contratado."))

    # Elemento folha vazio: campo aberto e fechado sem valor (ex.:
    # <ans:ausenciaCodValidacao></ans:ausenciaCodValidacao>, <ans:CBOS></ans:CBOS>).
    # A crítica depende da obrigatoriedade: obrigatório em branco = ERRO;
    # opcional (conhecido ou desconhecido) em branco = AVISO, não invalida.
    # Campos que já têm crítica própria acima (hash, versão, cabeçalho e,
    # quando a crítica disparou, cabecalhoGuia/nomeContratadoSolicitante)
    # não são duplicados aqui.
    ja_criticados = {"hash", "versaoPadrao", "Padrao"} | {c for c, *_ in obrigatorios}
    if sem_nome_solicitante:
        ja_criticados.add("nomeContratadoSolicitante")
    ja_criticados |= guia_sem_campo
    contagem_vazios = {}
    for e in root.iter():
        campo = local(e.tag)
        if len(e) or (e.text or "").strip() or campo in ja_criticados:
            continue
        indice = contagem_vazios.get(campo, 0)
        contagem_vazios[campo] = indice + 1
        # Linha da (indice+1)-ésima ocorrência vazia desse campo no texto
        ocorrencias = list(re.finditer(
            r"<(?:\w+:)?" + re.escape(campo) + r"(?:\s[^>]*)?>\s*</(?:\w+:)?"
            + re.escape(campo) + r">|<(?:\w+:)?" + re.escape(campo)
            + r"(?:\s[^>]*)?/>", texto))
        linha = (texto.count("\n", 0, ocorrencias[indice].start()) + 1
                 if indice < len(ocorrencias) else linha_campo(texto, campo))
        # Ocorrência real do campo (para o painel preencher a linha certa)
        ocorrencia_real = next(
            (i for i, e in enumerate(find_all(root, campo))
             if not (e.text or "").strip() and
             sum(1 for x in find_all(root, campo)[:i]
                 if not (x.text or "").strip()) == indice), indice)
        if campo in CAMPOS_OBRIGATORIOS:
            tem_dominio = campo in DOMINIOS
            problemas.append(problema(
                "erro",
                f"O campo obrigatório {campo} está em branco (aberto e "
                "fechado sem valor). "
                + ("Escolha o valor na tabela ao lado (pesquise por código "
                   "ou descrição) que o campo é preenchido. "
                   if tem_dominio else "Preencha o valor no editor. ")
                + "Campo obrigatório vazio invalida o arquivo.",
                f"preencher_vazio:{campo}:{indice}",
                f"Preencher {campo} (PREENCHER)",
                campo, linha=linha, campo=campo, ocorrencia=ocorrencia_real,
                orientacao="" if tem_dominio else
                f"Preencha {campo} direto no editor e clique em "
                "'Recalcular erros'."))
        else:
            problemas.append(problema(
                "aviso",
                f"O campo {campo} está em branco (opcional): não invalida "
                "o arquivo. Se não for usar, pode remover o elemento "
                "vazio — a decisão é sua."
                + (" Se for usar, escolha o valor na tabela ao lado."
                   if campo in DOMINIOS else ""),
                f"remover_vazio:{campo}:{indice}", f"Remover {campo} vazio",
                campo, linha=linha, campo=campo, ocorrencia=ocorrencia_real))

    return resumo, ordenar_problemas(
        _oferecer_alterar_todos(problemas, texto, root))



# ------------------------------------------------- validação estrutural XSD ---
# Modelos de conteúdo e tipos simples extraídos dos XSD oficiais da ANS
# (Componente de Comunicação) das versões 3.03.01, 3.04.01, 3.05.00,
# 4.00.01, 4.01.00, 4.02.00 e 4.03.00 — arquivos tissV/tissGuias/
# tissComplexTypes/tissSimpleTypes de cada versão, baixados de
# https://www.ans.gov.br/padroes/tiss/schemas/ (4.01.00 também conferido
# no pacote "Padrão TISS Comunicação 040100" do portal gov.br/ans).
# Embutidos comprimidos (zlib+base85, só biblioteca padrão) para o
# programa rodar no Windows sem dependência nova. o usuário, 20/12/2026:
# o validador concorrente pegava erro estrutural (elemento não esperado,
# conteúdo incompleto, enumeração) que o nosso não pegava; agora cada
# erro estrutural oferece o conserto no painel embaixo à direita
# (remover, substituir pelo campo correto, inserir a linha faltante ou
# escolher o valor na lista), sem apagar dado sem o clique dele.
_XSD_B85 = (
    "c-riJYjfK=lJ<Y`*Eg9GDN&O1&G98iTTbk;oYdA%rBbxSI6NgwjxMgVJ9Ym13*Z4rTpA!K$(LljdnTgEMiXoR-Hk?H{(aE>M~D5F"
    "9K8GY!9@JC{+7>+zZS>&O)<%5KNbh?{&lcAc$2XI|JT0`ii0-?%i^|Nt(S|VPh<AiYW>Z)!2rL$0pNUdS1cDFHf4UqQ37~f{Iy=B"
    "9S`7D@x53U^GTUc^BDMx`(l|-7fTzsQv*-)bv|Cq%1OD-C%NneziFUc74shrNRBq^#j^ZA8wrQ{`t?mkxvOGQ+?034d`-}9zPwy6"
    "){DtvX28|&O;V#<{1vD3hjO7&(CItKalTj=enioOHf7{oT`r5&n$z__eAi?#UoUfh<Agso;D4?~*H*`~a$ZjOLylc^iT&9%U~>!d"
    "UkthU*PxMry14v!Dqeo~EwAa0yEevuZpyoI;X<qXHvCmSrNHHF8+u%>H~jI4b-K)FqTS*f{fM>gbiVTGpkZ0utcvABJ#EDBWSx#V"
    "b?SbA#_rUqCcQp7`&uD^$sNB!zT~r#&7WdigSu;^e$n{o<T~`7yLCNz%&w2->tZ<<uY9f#NOq&W<cQ;SzTObCt(-E(RDLffIxsrO"
    "5Z$tmt0jcPKHeAe;yYgwOS#Uz-Dr1Q9wHhYS4<|rbmWJ)=scrvoG;f!xeU-QUl;Q!*znaS-j};?tMcwsZhqE$aaUMhrSJ`?m3OSz"
    "EO>EdjCoC4Ha9G+H~FgQ_uiNDeEGk|*l}{?AB!n#byci3cixG|<p9MYEP(*vN*aYlkOk(<&kwW3$^c>=zFVxzhlO}z@)5~2b#P8}"
    "F%h+!hVYv47JNx*Qsb%EV*~eSJvADqBqy&BDT}jw?V<P&)@2LkhxiJMx15!C7LtyML<ev%Xk*BUMGov+XJjR4!=O%!HRB$|3efbR"
    "@*ZCmjI)K9<Nb0mDW;Vs#d@gUak<UyGT&UXL14tYmuOj6)m`KJAM)8^Ihuc8EbqXV`1^}Vd6&<IZ&OPTnx6huOg8IEbFBb-2B5%s"
    "$$Pk3H6azS=jDx<qd`cuL@+8eH3c>a5kR#r?-d?S80}AR;IA0;>Vl+|oCEb+k`DE4H60=wC}Ko{>r>Z;?YwFF2%GK2eMy^E>T}w("
    "ahNUrVWbc>WQM7BPZrbic2P0UPb6zh%(*<d|89tF26lXTW`fM`|8!tJUH(@k&ucDfgBd*3`5;Dt@8xP$F6Q~nrvosgI+%r4Tj&h!"
    "s$jZ|1<j^E{lw+!Gy+`%(As=H1M<%%t&ZPcjPU?h`gboGLt8H{rVDakDJI4-V1kQ#TC65)V`l6{dM1g5HU=Hzq_|_>#R<+hzWde~"
    ")gW5Wh}p#k_;J&!Y_S+)*I;<*Nu~DgepYZnl(U6ps0j`=?~9fB>dbm`K3i{=c@Si^VT+c(f-R=yJzKjo1H5N}iycE~$G(Eqfs1l+"
    "l|+9ZcGJYZVuv^CvvGe0Dsz(ibw<WaD3<8a|2c;<d7W<3xnn%SRcNU1yein9Z7#mj<kyVotNgaOJ6$d*joVoB8ondOn97ylwYju`"
    "1fC~vx*ZbDWqzC28kdDbd+6&%1tK{btSSZwp3D}vrL`HBYUT+=CXec4Y-g=e+?ORRn$z7Y5N%)Wn}mt0o7tdJN3(8QGj2=~&1Y@!"
    "!1@$=W$&V<uWmYUrm%0)_%;LW#v{(~8%t4oPP3U*E~X2gDN_hYZKY5hm@pPvtcA@R5XKFYzF(V`_0!U>n#kI&JZ2>@p7NEPIc0u3"
    "U#!^9jNs~P#_(tPi3Wm!61P{zeS^AOt2J9ydJnA`(ZES&X-PHI#e5>z)WoAAIS8GNxQ6U_bYga~^QNc3#PF5XY+_$;-qF71dpVZ|"
    "K>*f&U-L0{8x)hpt;8v=60&!Hl&kxEt-e;HPN!ok)Fo5Wu8LXlkk8k}iiE7##fr~FN`EisQy9t6v1xI`)LW_Lj_PO5YSzGrme&l%"
    "Gx9gbOF}Q!6~7w9R<PCQEEl)=O0At~zVfQg5BWne^Q<gGUd0$Sey&dzD@AD8wSlGWZRTPEa3kVWZtksH`q!5E(e$pIbJ18^N!+{o"
    "oLd$@HyR^T3Z6+IHYsk)n-Y`piuLqncNMPLruHCbzX|Cq#AmegR)(C_JzHxQ_oc1UQ217#id!xNa+3+;Vf~EI5V;jcUy8T<!JdW$"
    "r@0eptY~48RgEGnvym$K;^t4L9WuO|<w_FMx)nN$parUBE%BR3V1sbMYP-hQ&@Nc5p&0AE2X=AK4>#4P(u&Fwk2Qp$&vq<Ou9;B2"
    "`_Ih^D}c{IQX$AXmK{@c<Y=PoK=jNv@LpVw=ecUaUt;6$xOA59F^$hQO|TMc%Xf80Sru^}V|_r~YQ(g-715O4zY|Rj1^TV4;R*A%"
    "nzodj5Hjg{vCe0Ji?d#c1~rK(aF-+aOiz!@7uxK)Te6Q=zVQ3-h3%L3RSl}yBEAJ46RTZ9@r4~gqCbAw>)ue(zOdQD$BNQqw=t14"
    "YirN1hBfJnl1|^*#}<5tFF4IRcaBB!Mnm8K45hq6>z<joJ{bF8%OQ4bymUTcTW*hsn^^DF0dW1-qZ!t;LF2t!8Qpt2X8~<3la$(7"
    "t!_&-ofy;Hvd{=*p_BJk6p9#g7!J*`sSS$eeUmlX)9)GF<F;~X@_8=kOlD@EmovOIr#9zyeUk0&^3-uuV2ejMORQuEr?&l02dZE+"
    "kiXWhNkTb4EDrPzuPzPe40^6bd;@j<tvh|tqO9875?ft0li*nUD@-SOX!K3941~Ob8z)y{O)iOS=P{an(69wZhMJR=<t#KQYam~L"
    "+d2gaW%w+=;da3JS{hBAn;pa7r#A8h&twJ7^&Z>SLldj=293d5!G;h0U&K<hxH`2KeOt`OTa3Srm+0>-QPh^{SCK1f>*krqalSD8"
    "@KGM>v5mkwp!FKIk9yD8ur`+EZE@#^l%{1L@j8~KE8i^a6V5J31Au8pKk{D^4=gQKZ!6smmc}hhL;O<DciK@(ALNzCi^n+h;p;As"
    "fxOQD%2!9T&F!WrW8gnB#==m?!3twzbf;wmO%vD$#!6NKHRC2x{ScJ>P}sgjuI<nm3Od+htKoPha!uqPY_qj4Rz-crOqpqn18D1@"
    "-7rIlLshO=PK5Z8dQf!^Ti@2YAa0%h+?4l)`|8@Q+H|rukLXRWN!nhwZ~s)=z$$%3{W4p5g1#ufP>uNX3iAy>=XC(~GXOjij4#>a"
    "ax$X~6YJvcenB3Ho5%9Tf&4XZBrqB;o3XX-i`a5pvzh`h_Uf5i1*+Cy0i(493T#NZ@#=as9{VPv006VLRLxsN37O_15Yf>21YE6J"
    "h7lN6d(&pG4UO3I{<`Dy%Y^4zq}MgmcY%|s(1BFt1EhI&lYzR6`@6zpf;62>6@?lM51j28b_Y-31AFi1bvc7!z<D)$n>mT?zQj4k"
    "M)vvVhV_;3<W33KyZ8Arv;i0E|MR?D*ZXCUX+-A~6qsc(c3KG{&<#Q04HHwVlVWvWtl+gJ=LP>eeC~OofP~S=#AEulFCX~Qs&=-k"
    "(5_eDv8>?$S01IFc^Kn$DvSg=5cd(Z?rGpR`P_D$)P^R%)x5qidCeW_Qn-^J|KR>%<k^Y&UEu)Nv%C(2@b8Di>@b?Q#>gzyeWe+V"
    "4Cg&(I~<4&5V{c=Mb$?4swC2FIY&6SLrL*0!k8vvUn#h5YJGb>gEgb%yIsw)HK(zSt#tHA4R4!KY4|p_*+z?NX9sg~ed_mRG(PfM"
    "1u+q>itnV%=$p({lb&ZAwnCZiYv&v3c8GxA{dp7`#z8Y!=!yJdEm37#(}{k1xGE@rE!@p@*K=~6+D1g_`b?`FK5)z9oIY(MsVE-%"
    "{r0QiaV1Ngz;8r`&%MvvuH$Cc;|?`ukrCBpe#E2vY9Hm3Lfz2Nu8Rr#=DgOTFo@3Gc<m&K(@xxQgpj_Vz5aX7*6&p@-3W^eTQdx&"
    "*^REH#DwhUJ2PWp`nh6^DqjR_1ShrKNV65y->(pGfTg@94h2QqvwWiB7sQo$QpVSfqkx(qpU2HCy+#v)I$P%RpLQU*4VmlGK|3Sr"
    "#5e{tEp@37KF@;RJNIi^<O6Gww+dcZHm;fE5f^zhV}BvCKQ!q^^Yt$xV!RW|qxn6W(0Ja-r(5Iw76Aod+wY};OF!Ntr^O$OIS<62"
    "mJhG9<5!v;_q7$g^rlj3N|5tn&u%<<K9U!h=fgcsFx^MVRX5J3uiW^TT5knT=J>dg$8}y#tJx%W*4taDPSF;Zy3??sogkmr4qh)c"
    "O(WAG-CFS`Avd6vl^QGB)yZ(FY|Onx?PQd%^@`}~#Eqx;;5op0OJLN4O^CxP_n1nYuqZbjU;04*5Fyv=ho;lHEfc32X;*76SK~m4"
    "e&!@?ts%_gC(pw`d;O@3d_<f`*^46RWc+9=V-?QG__ocwCg<}3<w|Xfu`1i~jy`d>%{eCD2K!if$8|g%ROy&^9W8IN87E+9_o$fG"
    "r@kZ@W~oJ7dJ>b<Jec$P(IQ;-b?zPa`Hf$``xJlC6Q?cNj38Q@Y#I~w`Ah6S{gTs(nB2#Ylq_l{=<3k|K-l`gQFHq-d~};LfcfN7"
    "&{O59zTXNs@e)CWk`P`tyOBfpB5skkUw1}sT0h}1UK!|XbC4I9=HH=!nWfX|#&d^_TRQm9wNM5O0&DvjJBHMWiuY!CZ*ZgEXQF96"
    "UOybzPJlRc*E8eB(YsEg>yldEos>N5MN?L1<gN}Zi?j016E(><yY)c+TBlZu@H`Vhi10$;r$hT~6N52E60d)Z^hm6ZzUc~Asc4;c"
    "pysfOxzVv9@mVbI>B1>KHPq7!O-b8-M||?c>PvaEkO9wPmF&<J7g;Fwoan~lZZr4!DYfo~h79{<J*HKAN_Gc{GEVip6T5fGMCVOE"
    "M)jm}Cv})BYoVEp^qg642kdw!BB73_ky3Cx66jSSsVShWN%53WEgBM_#yD$RM-fp<XfT=7yBAa0LJ6xD8X1xHh)(1qs)B8u<cm^8"
    "Iv&z$$+lh&X`>2T>{Shl8O&|9j+k+W_oNuUR=CNNLeF@+xtiYnf@Na%s+^PQv$O&&MhdNloK?RfG3%XZW4L(SntV|{a8Yp>TQUmi"
    "7WdrDVt=f{JYZKcUN643gT6`EhI4|L^k;PIF=9mArqu(w9UHDCPd!Y&)_53vuMwN?d%H!#S|i$lfK}4@h0mZ&nEad`Xr@Ba)=70A"
    "0dIL7@q>)jG?OUcz`i&UUhL(<zsN<*bcI~`n3y-+*q&8w7&my<yE;k6oel);d%l^?zSglRGST&k%&bi(X**{dL_PY)zSmGRCg~7M"
    "Hf#)dh|0?lTdl=cf~93u7xc|@w(AA~sDyjkM6>GU?pzH~^U<2A4$b9JfYncX)*0;Z8g4O8?seTgWp&T!AuatfO~Nc-|KY)pdTMjS"
    "o5Fm!*MP&gaGD+BhT6mdJ-@py73g>oQDxTa|L`pHys1D^R23z2@6C64Etd>g#{pzv%OSrHn6X()&AG%=5yHrmxVclc4CJNZ#5mn3"
    "OM|*LK5m^ey=f&UzxJn<h|%i1V(r##o!`vz`Qn;CC^l=VtOHeh#Hn&%rkCW8jg?1MMj)o~x~fjGI^w!gxmfyz@uXaCmbb>nr|0go"
    "O(<s{&8Ad7S}u7RjcEfW2}TwG|4O74Lq>>Dh%|>dVrs}N1U2P}JUx(ID}Rfbj3NNK*ot3xs(Sq@?85aH+aJ%6xc$7Mc4LcR6&l3o"
    "F27Z$MZ|3)x&6~GqMsJi31IrC3)-}f^1J)+WM+e22q+V%=KyIQyEM?8C;JM&Yt44B4@?6HpJ8sXzUHJ?X0&hnn(a-#FXlezBr#RL"
    "yS$uvK>Kzt>7At0SG|b+VkNhXtGKP~6gk%Fu<cdols=y<?iN#h|31}Z-BI<_Xw+ydaEB+Z;`>hDtpz>v(mHlsKr^24q!pD+TEtL_"
    "_;7k7Bp9t(xZW%<?_uC=xjxQZ++sNH?Z>E#Q|-v4$;ycSrw*t(ZnBTM%?jI{VA4zd4PsYs1Y;2iarQAX&ytpZtC4+G0$!DXUq}hq"
    "b2<$web!U1|E-qnUYW+L&EVB$@M<%7E}Ow)vNNR{KbxjWDtUowx<+tvgR|0PUaah3W|b$6IQM-KN-v?mnm8qZtrPpSS@#X(7TKvJ"
    "OJt1nWs;;@h4V@3)6wIv=$VsS)$n)-<mBTlw*rtXSp99!Zv7ycc0<7Mp3Wx)<3QRuAMTHHJMfpk%{aQ2J+P0g%@~R%Cr?irRMS_K"
    "cK`B?MtH1RIOFL<&%^&Wvvqz{7kZ#0?R5bEFdj>EH5uzWi7%=?6eF?6%sWobbzePWbDR~0l+Uuq0<3+xQ>5%^Yv$ApS*9SE>mgUw"
    "?%UzpDof+(m}1nvlUn^9CR*Ld=Jv8(%5|L{=1lZW;&_{+;+(9jbCF{6q`WP87J7J#jmukcyD%3HRfS$;`wYyH6TOX8^z>VSQv=O="
    "Xiu`)H_%_n>Yq7LM~w(`GG>?b?3Gzfm08D=tG2G+5=j34hIE>UZJ|6OV&UP9=mGZ5g*uV!qfCV6Qmkz~%A+Pim7~@!a8upCTr5xW"
    "bsp}OmU!1q=<9r|nmPIlmrMlco=+=n?+bW~xWv9`vChlY`{ky&*BrDiEmQ%Arp{WXE0B{jx{aEh@h^e9Vi4S3&c#j16OzJD%Kdl("
    "M$JyRRIMm|7W6zXe{RZY97Rv?j`&Y?dK_voLr>x;Lwl9rldPHK{~$G+q8ga&PBd)A?qXZ02^9-3rc($wJef$IR?QkcNrgFIqKT|#"
    "js2q7xigJ#XV5R^edcUxc^Jx-#qCqmM3syfU%o}&CHPU^zhx6?T@@>>qal$mgmY2Ho42fP0Kn5)WXR)+sX7Pzp>Bw@dF6DYG%Kg6"
    "p+Z}Vw+n4}?AAB9DX{{#b$MT3{F2%ZE~MnLATYO17&HrI7H=xd7r8ySF?I%_nC*R@aW&Kgw3fhZ!3Y*xKc0f4GU~-8(wpD^dCuQ%"
    "Y*DO|(oQ}-+FaFf%v$lPvwtr}kzgM4X=X?5@AGxJsfGVDD65MvwjE^(LWTkv-xUCK_nTXnT8v5MNhkm<!@>=&7Z5C3J=;2R$t_6J"
    "ZYx@IW?u^Te93*B&5bkn%O~zz1|4&dq)o@TX?<PnB&bp|y0AaoOh0QRX^cZlgF0Aa4S$;Z^Ic&#aPJx#(qzU+JX!dUWfVxxc-m@G"
    "n#n~H(-@?knQ=wPTb888X~S6<D`U&ah0V$9gPNglp23vbP;}4eVb6JS8{<#3Vb|@irm^fM>TB_=9Y@57{l?QA-xS)~Wi&?Mkn&(}"
    "cB6m_>FKi=#HMDh3Ez+pdXXWYe9(%v2Qz>Zn_VLTs#|!~kReuu1EShe<FU|=R?3=m+I*$gL3GA~R?)9p&0ix{#&AXm*p^NfZLFWl"
    "fLU3n{f#|#Y-+~;u~^;nL20hj4rOm78QvC3pK9t?`9#8p&26!?*HlQ=id6S@&?p{P<o;YsS5d=v!tXCoi5wY{MIXskP}NCn2+jz9"
    "G!`;Ja8<~5rB$+Bh1_VQY&{;G>`A<al<j&Vd;9cgrLFAzT4FvMz5&tx=kDRU2+}~sN8g97>~OK#Pbid9S9c|_0!YFLw1auKePcG>"
    "j#;5yK;G9*>(9jg=S$RQ|6VLbsk~|4N>n_RNuw4x>}#whH~FgQ_uez9yZm3$;ndpb+dg&e#89Ah_&ha|aaa8Dh!^Ev)K$4-Jn4-E"
    "8;&{Hf)g5yNAKP<@EzS;t@8>ap}_CPHrnW+4a`_^AZck1dY6b<WGfQR&0Spwn!Hmwtu~r+W34k=J2`=q6G8(Z&G9yiHmt^;-DX(F"
    "_h4{SW&{L<2Zv#77bf_HxI;F#W<%6I-0>)|Hs!VH{c>5(dBv6)U17D&CS28~*u(ZaV%sv=PG;QiBrYhD7z^2N-}S6_J@kLOZ9$W;"
    "@Cn`LH*vVWNCd}wbW;WDtPqZ-k6?gkVgG1ptMITvKcg_`W2D_K#4Y|)7X6mXG;RYHvzTB0Rx^^jY<Xhm---BH&wtGBwUzILo_csM"
    "o7$^lBGbS%Z*JL`QbTVI>Eh<kLQg5nQ}~#-f*px<6K-Su+`3e}S~nJ~o}#@WJ^M4~#-}r~{_+X$5%srzO?)3w#_^@5r8ixcT4$a&"
    "Gg(vVtHCoDj}?9PEYbAsEO)!anQfH}!L(^n5oNB1BRcS+D?C)vII1#vvZu=A$(EJLy{9!!<RD#I&9(>bIU3Yc8gL)FjLJ&YD6`@W"
    "^sQuE>s8*!H?-8HRsBSd?rUW@CDWdo*%8>s=a)Q$np?5d=8y<W&u3f>W@xSp?yd82F)O^VO&aW1lPeRmV4i=tz6j-?e$EkozVYa^"
    "7>~}j<6*dq>*mhLupZ@~Op~PLY9@TpNu51zN5Va0IhgGZtArNl4leB1=*lLI?z^ec1^ndWLfous+TqPM1!j}s{yYEn2&ZF4FAJYT"
    "w3xEp<X5X0sFv|l{&CTRtf-;6$>$Tl^I(1}xP)ng=$O%^IcaJCN)`)Rh4)rl>_O?`COUQEwsiZ>-M`d#_=LK_XJwSDwv>b(>AAHw"
    "9XEs8+Sp#05*k&^AVO0$gR~44a}W;CYK9e>;OUBO2Idjaq?$X3&iHLZf{Cu^nkb!mPx_V+o0dVqe>6}B^OE|xufns6=Z$Zq8#Q9!"
    "6){^hsiKCxO>BZ8zU^|cY_xR|6f>JO2B}>;(Wb3it1!~m4HYrBX{$xM#*~#0k~t(c#T!LXW2+$Ex>?Ie-nwB#bgt7zqiCCEaiPO*"
    "_$H5xlx+yPpei892+pW5;Mutqd)qYc+e8A_ty+ZxgNyQ*kRwsztys2<40glDw}|uQ@6=mG_S=diZyCZ`hlsapsL#VKqh=$U(v#9d"
    "->qh(88zHCXt?d?qljQ!&~S@`E;qvUsT?@l9h|Ro(`HPW^Tp|h14iLv6vgRneO}^Vd;EMlBIln+#qPPv_~{+D6bG{7p~u%UYqdW*"
    "izB-(*PB^x?_oQB2hx%!!MJBrFMlZfzLP4swlXz)kWZEi8^SWbZz>c_k^FpSw!V>v`gnT${$fnj3E|z~yP~GuyaQ$LnwAS2O=bXW"
    "6av{(D>&B1?(ISvq?Zlh&`SZ(^wOS!UQK?olnc@8k-}piDb(jbwB<Lv3#9@Zu8ZYeIbU2ef#G3vF>bO%Y2BD0UZNQztI)J!Xj|<;"
    "+HM>?X_eZzqrvO6vOhOi(zlMJ^SQUaL@E5_86O_`wD!s5FL8qP;^eQ@$CoUBt?BkW^4Fo)p5<?(*W!Pa03JN!nZ950cAi@D?k+-y"
    "?Ih^%F$Jh84RyCmUzOxn=gU{;%l$ZC{wJ0!f34iT_sZS&WSuls;%@Nx{8|?&dMfWt<!QpC6;m<E9PLK(j2h0DSdmdm15(7(ZW+1j"
    "er|+!z)WxAJ(B020*-HilUbWQuyxudi?-hx9r91b?P5|ch=a_UJxb4Qdg>e0B0NyEVpa0lNN=HKH74rh`sAKt^k(yNzG&OUP_K6B"
    "&SgGbs=4q`ELRpjZtj>1i>%d``a!KLEEF@YVc!w5skp(~mO^pDJ89iC9WB%|>Hp@b1Q1<>z4BJMa!^+#J+((9>(hF5r3a<hpHnSw"
    "gKcW31#AbYTm$U9(AASppcedrr%1i0OoUOkuWDx4=ZUvDuHj7$mwa2yroicpO~0FRCWXMRBexXg7A&N^L80H0MHxK9#vUE#^GPww"
    ">l9$bZMTtCoZ%aBo1g$SJMhG+&rmJyTBUIo&x|b&-aVCVwaO){znKGx>AceBvje5YYn_mj&Y6yet2~WqEPU#%xmhi@u?^@$bLn^`"
    "c^?u8fIArYZ9tm)Gp3+$zS=a$zDPJLAljN&2vHR`-TqGMnd3zHd+UC<9%$OkLOx${H#FY(Y<FTd4HTcH#eK;*zfeSkD9=|vgq&HH"
    "^INRAzuBJ$@BZzHFy#u21pfCy!4yJ%Ct)bkgRg&o)#Fk>F6Jd0vAnU}n*$zg__=B?OgSWc+DQ^_qhuG|4la_e&;<|DG)p>}yhzlY"
    "-cVi)t4Hc0l`v^iUC2ji^(a+$y6R3>-Ra3YUG>s#)eY4uQLPfyDydr4Jyegf>XAaIx{+iGrmwnDwd$*jfdU?=J3|Frb?mUZP%xdY"
    "y67w5>d~RRqh6YDjS&|^^{66dBJZefq=V`!Dwv+S7)Y35MIYIXZcVYix=`JaBgm-IQx`*dAv?w{`tm}Oj$J6=Q~`Gta908M6mU-g"
    "_Y`oZfHMW$SHOJ*+*iN@37p9((e0~?Lpj{tLv?4M?hJ9!J?w!{Y_xHQUG&tQOx^)P_AzO7A-+^xs5^p&47Qrs)##|PU|m(8GgO~5"
    "RG%|cpL3|@MykfWr!F!z+-m-$YHFowYIW6|?^biZr^uqZ(U-%`F4P@07X1o1Q+G0TM-4$wwdyH6y+qwnbndB{(Cbwf)gyV4^{WdB"
    "lc{%Q>g}0ol_@-#dV8kco>d6dOEcA<ObvG?7f5%YdN@>=hYHUyt?pDX)uU?KRD6RE+@bhCgM;3I{k}5NS4R5ENPj~{Dwq751GaGS"
    "75qYUm0ieH*+~-lqgK0IW_;OqjP=hhQgtV_I6|U0LN}4$B>(Cp>Y}>SRTn*Vp_<C2!7c{sVyG?-<%Jr}BvF{voJ<mhIZ>DucTLoE"
    "O%jDUQJ52jS<PfMh+Q=t>_TBylU#8gcA+q*3bUI3Nvbd_zMUxQBo%$S3UgOsRxDjDOm?9#cNJ#2RJ)J0P`e#lO!lpH)=w%~t>l#@"
    "w(50fEI-!!UUi|!(NpB;DRL+Vp}01?P~_+-awy(WOWe%mFCB}~WHmxHJgSviZ0sVnxKfg-j%BK2N&`p~!%DJ&#lmW#o;ZR(b(Dij"
    "T~L@S4wyBwLaEs3%uW7uGM%GoTrW-PJL)1;46(w}Rd>4TPLF1qj7<O`pTg>*mq?~5S!Uv})vmhesf$cq)I3;WsnB6%i$|(?V)N;q"
    "yy(?0mEGv6xAzi>P>g)V(m6!+pa!kjekLEO-e8t>m9o)Q$`2dmRQ`wu{B`m|YDGOolAhq9>LL?zMRY2|WMtwQA1206Jx}DFR9;9$"
    "S3FWMsUf7;#ZWfyE0{ib4pUYz7z`a)R-bVK0W;{yu^sgLAnRb5;$sh!tY+Y6T}hDlYPp=L<#JZRsO55|*74c!RqcNiwZF2rEJO~k"
    "Dm2^B`0w(+&Wri&`p3aLVQx`7fFo&k`GaS%V*k6+(XEQv4<k95A7`rJ6xx8$1cVkK#FqG8A^C;W7ZOZJdqx`dMjT;Ay+Wu3Li!1H"
    "K&S$OCPEMj@h?O_#6B3l;GFy)F<Aux#UvFIR7}o8!Oq0w=KqLk-V;lk|HFZW{1dWH2xlSMgjf?IO~@lLphAoZ5hf&(5JFh!VwrPb"
    "A!5W#%lOlNB9<cmhd&h}K+McOe>&h#g%B8Y#Y*M>h^5M(4*Am|e>&t(h3YBP`{AKRTpmy%10+-$`elqA&uDpF-Y@n(3#vEOiPA@R"
    "{3Ic4E)*o^^y5^jkQ9@}E!|G&#75hy4Y$~rF(%6TovN)kEjQZS=WA{TX7u>i#relCC!@=+|4!aye;=q8JgP}ppSk<emT%?pNvHFN"
    "GODG~$}Dvn*|JK+6gT#q)NR?o8*^2wH@gXf8wdB$ZET*jM$G!VVx6;Du_~IVR5j2F+R#nvud~=yYfe=&DT@OM9^+>v97}&dbs4FV"
    "$$lHJP)+BH>1Nh?)(WSmv;1bs#=$$1E@@5QuZY33(xuW9#+sg)HYpXJ`^BonQPp=*{mX-CkF#BR>3COJPnX>z_Qw(T5BTF~e1ab#"
    "%a2C*Yji3A1l*XvZOq>`=KULUL}T8+G4J2`2QL55Irw|-Ou*HGkN?H5IHt>wTr=SReB=*4aD10M5BBvXe=y=*xH=YHxVpp-3SC@%"
    "lz)kSv1g~aDSk#HaZdt{WHSKb=cD`q1fJj}xUYWry)p0J^=E#?@t&RIU*6x(UwD6cS1<X^bKYI?`089B<Nt7wt1;d*#;eBX#;6#@"
    "OCl%kiaR4j>0yc44lc6fTX^q3)sW&`&p4ZmexJ+bCARvY(r~CFyThsX-a=3x9Ji3)Oqbyri-k%*tTvF%n!ifNY+|jvl|E9|@dnfi"
    ")jGdnH2)Z~uWOvWqd2?Z$-=yMDEL9gLKu%JfaEftEWG@cK;<An0d<<)Wfk8dFvY0Yoz{AGr?s-(32NNDg)rn~!%6|~DA5_9t5)yF"
    "Gr1Y#d#mkf*2RP`rO)e9l(x)cIfqrGgC2;~FHaixL>*JzXf;;h5!!NaoFOqt(d2rtt@w?nl&3qIAAJi&$f#n`LJjBb%pmm^^T}u!"
    "u?sL;pFa4Zg(5;gxA6TSlttkJ3PhaX+>0gOOpCVk(&H$%Z@R^&oN<kWYaKqEO>@WWOclD=p#0VjwNYAR(h+Ni{iOKm;-`n73_pGR"
    "4Dd6=57rV^6ONeJ53pcib+EK>w8VaZ1q-Z$CDuuRB?XogSW;j~fh7eN!K4x#HYGS}N^sDW;Fu{%@hrtNoTeqIdIq_LPf779I7(qZ"
    "q7(AiER~!TpOWHJQhW+5(FqP**blJaQ@VJ27jN(4?OnXRE05;z_AcJu?Z|fW{7xO($wNH+01Ms@J1zSG7QDSH-ws0Jl$-qk3kcZ-"
    "A$#ax4;}1v<jo#_GW_)MGr-RfKLR!E^6Up#<W^R)P;?L`SoQ-f=wJ^W?4g6O$+90{K?i%XgBWSpX4wz0q`;B_OA0JqVCe!&7g)N$"
    "(gl_-uylc?3oJrpB^fA@ff5-gk%1C8nP5MC{0#6T+ljaL(Y%l5eKhZ*InFcKPai)6{0#Af<{)GrgzSTmeGsw_LgM5t8Q?_&yl8+I"
    "4e%n^kl7D}7G5;Kiw1ZRPUqMUu;4`lyl8+I4djcY=);H&Fk%CY*Z?Coz=#bnVgroW03$ZQhz&4e1B}=JBR0T@4KQK@jMxApHo%At"
    "Fk%CY*Z?Coz=#bnVuLQQ^nj%YEInZ90ZR{9dce{HmL9P5fJNvZ$q-~6f~-T3bqKQJ;Dr6aGy}2@LDnJ2ibGEJ11wS(23dz7D=hTv"
    "2Uw&|0kRH3R#@}d53qo&Ly&a{vf?a&{QwKdIs{pVAS=!d*blIPtV57>2(scJf&Bmr$T|dBhafAC7?MNK<q&i^1YHh67r0umpFVyD"
    "_<^1Ty1*@i{QwK-atOK{f-Z-k%OU7;2)Z2Nm>z;Cg&;~Hh*Aimv?Ki$;5-09ltK`t5Jai+WKg~izyfyx2%=Q^IN?RoTS59NNKXZM"
    "%q6`Pq>qC1P>}u!(mO%=CP>c&>6akA5|mGZbc~R05z;9_p5x0SAn6Vvogw7WzI230l-~t@fCVptut_0oQV5$A!bYC9rVutMgiQ)z"
    "lS0_YW4#m-A%#RpArVqY1bI}OLL#J)2q`2&3W*?3YEwvr6cQnYL`WeK)R8qLLJEnHLL#J)2=WLwg+xdp5z?OANXo4w`U!rWf?ucL"
    "*Qq-DMnA!?Q}F8){5q{%fPe-4%+Sva{j5&M1r{*)6bwEEgHOTW<$-ky2A_h#r(p0Y7<>u_pMt@sVDKpzd<q7ig0rXK>?t^V3eKL&"
    "(?M|d6r4Q;XHUV|Q|WgB&Yps^r{L`AK)wNA1kRp<v!~$fDHvc12AF~YreJ_67+?wpn1TVOV1OwYU@E;lzyMP)z!VHH1p`dw5hWO4"
    "3I>=C<=Zjt@;DO=Fa-ll!Gcn-pcE`91q({0w-;DY3Ko=t1*Kp?UGR`Dct{sKqzfL>1rO<hhjhV1y5J$*j%=PNCkOlhO9Ctju;9=i"
    "%4`?PY!}LG7s{;kpz1=I?LwLDLYeJCnU%g(><3s<V1aSJBX{1|dv~z=?qL7j!4A9wdr1ctlMZ&|9qh?F*p+v>zyhy@P7hdmz|sSj"
    "9<cO)r3WlMVCex%4_Ku02RtY`8L(u)k^xHwEE%w5z>)z=1}uGG=>tn2So*-y2bMmt^ns-hEPY_<1Iqwd2EZ}^mI1H~fMozI17H~d"
    "%K%sgz%m4uA+QXAWe6-oU>O3-5Lkx5G6a?(up9!*A+Q_*%OS8F0?Q$=90JQBupHtTrvvi}CN1QV^qrHQb6w?agGmc{Bt7P&znt`z"
    "lfH7&Q%?HHNiR9+BPTuNq<@_Bj+4G|(lbu_#YwL?=@TbC;-o*E^oEnZaMBY_`oT#rIOzi?J>aDOoAiE@zHid=P5Qk_uQ%!QCY{Hm"
    ">zH&LlWt?uX-v9|Nry4%E+(DDq|=vl`H~J_(%nn?cu5a0>ED%sYh>UW8MsCUu91OjWZ)VZxJCx9k%4Pu;2IgYMh32tfoo*o8X34o"
    "2Ck8TYh>UW8MsCUu91OjWZ)VZxJCx9k%4Pu;2IgYMh32tfoo*o8X34o2Ck8TYh>UW8MsCUu91OjWZ)VZxJCx9k%4Pu;2IgYMh32t"
    "foo*o8X34o2Ck8Hq?r$fK5&f;Tq6V5$iOwSjvN4(|G+geaE%OHBja47K2W*)xOjl&Z8V?EHmlgfGC_LXL=u0RLmBVt)?3-Q>|+Uz"
    "@;skU^62O)-oh*q*V49Coq_O(VzTYWi%+BLi>srLr=PAb=(hjdNKXbD!#_VCosUkAPEP68bfeQxUq%<-&M&S{zkT>T66c$^b@b`<"
    "zc2U!-^Kap_}j@T>)-hL>gam(<>K4bDeLK{`sw)k==$^c+vU~8^~LeUdG%m)eRO<u!S5fRo{YqojkRa0-O*=;ZuCDKmOcG)dNn#5"
    "9Upx=JwN?0dOwoi^yc9B=+p7(`H|=+|MTMG=T8idzv2Dqr&HEubaXZ1D6USAKVOY6zI`~q7$4cav>#Tz=1)%Fqnp0_6<PFqHb#?J"
    "N1xcRj8DHEUwpcDpI#n)I8tvkpIn@<2JH18#Mh2T*Pj(JD<WT=jxR69oRBrOxpBCrr;UXoc!k<SaC{`EI{(tqd-?h7;+r-GdUs5M"
    "RI_n&7xsY)t=Z3Ko@2w7j%qu(r)7i>2ywb{Sf8tI=3>EqET)d9O7#U@!<R=Kt>A10hbuT;!SM>tS8%|B6BZ#8Arc`GArK)CAr2u8"
    "Aq*i4AqpW0AqXJ{AqF7@Ap{`<Ap#)*Apjx&ApRizAp9WvAo?KrAow8nAod{jAoL*fAo3vbAn+jXAnqXTAnYLPAnG9LAm||HAm$+D"
    "Amkw9AmSk5pcZqj*czkj;_iNNTux?-tq!PV8VGWFcmL60|0Ndew_vmw-NwifK{>}f{`9FjROTne5l_6`+6zKMaWuUv=RDVjE28%0"
    "@w($-?QTcx;!~^CNHTAT&w;V?_K-U-4&c04=iP~GmSkqTwA0WofBSz&Z~sTOPCHd=QSs;UEb6W7wY{q0?Q(N(rWyz~?p6(}Jd4dO"
    "jZP<Zr%~2N^_cxth&fcwp}Ce11)q+?tn;>$u>bULZTQ6c`*^jY26AYhba!8@Q79<bruR2~Q{z*#kI?S^AroBiC)bQn+EZjp>b_0I"
    "bNt0$hXn6Ded|ifn(u6_t;@x{x|trBNO}!OdND|{1|(Swl0gHKK@5^%1Cn73lEVfhhjE|NYyUYt=W}}PKgUKQvTB)Fh~B@kP%~y~"
    "p-CIaBA9L?T^O3)7HF!E`XQIa+E@}Y=`_24vslcEd|p4QbE>hYCEH!z@=9;^TdQu?rO-p*T^qa?1n=44Sr9z4!G}Tcp$(pdzcr~o"
    "R?mIqmB(BP+KjAki7l&jIXAQdQ%f-9R(!+MXxNQ!*fkpV;v4pihFN^W%xKt;Z`d~)4&oaQjE2MbhC_24J1qvXV>WFw2h2&3w3r2n"
    "ISrB)!<qCfRjWnQ%+j`6Ok0yo-4;!|R?`+_>Y8NgwRmgKd~3f&)4ths(4y(UnoXTnGtp|CwP~E0jk7jy&N@!F+x5F{UanSW`DV7J"
    "H+v@{CnD1dm*rwK7lmMWCakOCj_aN4Lc4d)^A2i%e-WEWd4ngi`XgWc(4LPcKZ?6tyTP-}jpjVWgJ)S2`SAEAl<jW*esgfkGgqm6"
    "bl0P?kQ-#`T$P*ifXvgWlGd5&+v@y?`O?UzNF+`)>x#>}yq%u$mdF{WGIgP)O4p@bY3cN|;s-pjrAnIpHzNewu=n_$osnZA{*ig)"
    "j;rtf)k{|MO^8_(p2}6)kUY4d1`-lzyBQ_j8qalIJR|dDDBY@v;?pST^gSl^bo8LvMSGj_UjJMp2O*-0MJ_@^{WL00Sdes@NC9<m"
    "DS~Wxjyx@)AMV;1am?XDtNS+mRX(M_<!u|<$(SBUrcR~{j;REu_X9M3_jHM~^UX>ux#Pw3i{P$R(qQ_DS#3gZqA6foRuBs>!7riG"
    "VJ;=dM<>@ILPl~APuG+Eb^Xx?!ljLMy!jjyN?taFtn8uTl-#C-sZxSg%0seaxw`mz1oA^%be>^uE-4gQC@4C=end$jafHt4Tjv0m"
    "f9_g$XkFah&)65eFIj)rOHt#CfR<Dgb<z1z*o3JjtIeHvv2f{2*0A5Y^!eJZyx^=Ur=WwKQMn<XG!c(!sthw#5o`4eS96G+<(#}i"
    "kn;$fKt_8D=0~NBYk1DeyEAX$8Qww%a4=|NSf?1a2KKEpvURnJ(4bC>HDgG{DpaDQE(kDM^Bnu8fiS)z-ka@e&#P1tC9jB9@%Jjh"
    "gi~dQuIFx7+4;Gis;Y{1eVtx(;rC&5fp!~GEhda#ptP{c)9gp36+|GaVi@Hs^m$^^>H}S<&rgTQ2Hv{rG&o)9y)GIU{)jg9$+e2h"
    "Em~D|k6W~H*fRZLqy#sl%Y-Q6Q?c1kBonoYyiM-E8#;qL5Hzc_-T&#p@DoO*Ow|0=1~a&=^FexED4zl%3&2(Bqx?1CsAN<AG*krt"
    "rxAFn%JLd=L`6FkkF(3j;k%Lk$X7K>ObnSKDY&?K<!he(ger$9UnNvQXd`Z@uTx2=Nr{NoNMfuE0e;-HDqAeZ*fkhldQzii+F-#2"
    "QO*{Ylg+}c_*bmVS7+9n^BIra4T7vTY|-*pu*I~zUo6!m)Q+)raH6JC*V<P7r8GHll|+9ZtR2LrW`{TGvvGe0M55^W4yEJN=7V!M"
    "lh^4cw>zZsp^7zminqMmzS@a_?}+FAS_xj8OB+?-dGe;)A<@*~`veZ{p|2Yih$?|7tX>9)Ubo(uAyOfw%Z<>gkFl4wMsZ)3%4kkU"
    ")yMEn!o=0hY)~>SgFWNM6w!RP6c4OV^;h;tYWiCFbId91n>4<<b?wF@&M+TKQF>0ZnN%*O-da-dz^YdY)dAfr%5jsj==-&4SwAi9"
    "s)?-a-(yw+<0)UsnPVllF>B6=1UP#B8(&@=tI8kKYRy))j{~V0(ZE_sO1rNY^U0$2tZ`K&2cffN*N`D`nVF1|-GdpiSDnY{2_xMU"
    "l19b5D%<0MKl`KJKqRoNQ&}1`s{8auxw_BS>btG8UBimT)U~T(Ry^>Gdn*#MVjL?zCn-(7%A<G?N+#;AYYptclT4JJ12@M@f5C8}"
    "0@fgIg-3kOa&ep2rJnPZSAl-WABvf0jg@AJzGm~r&-KY-r3kIpR@SR(8$S4iTfXtNwo5YYsBFx+r84o51v@2ysA6loDsvIm=Epvb"
    "dXUS@?25DIpU9q_JdHius#a&p4%(m(b#?WrxD};UO%Z~J^)o`h<u)jtecbW~dzwaV%Svxk0{Ss(Q9H*tp@Plic|y<G^iW^}x<0eL"
    "hxgQ;{{8Ayo2B%QCd!IM&wK;##pQUOt0w#<HvUdz9c-H>vO1(zoKmY7$#3J_$@+l0)rje!E21ek+KZ-!`v2C|PyJPiw=HyBH>gQW"
    "fx8^xMVFi3ihaEDh2MuSY`?s(YEaFR@-6T<@z$2*3p;>BfBdr7JzZh--L9MBSPk>{@>FQ2)jqld&386H1-Gftm5rnMxv{VMjLlDl"
    ");*<iU2gUvN<t#Uc&U|M+cb=*+?-~n&c`!lYGcNGXJ-F?I!6wT|B#g0c`MMCYC18dxn&a*$U<Hbttb>R=0s+8U&eNeo!iszcXSxt"
    "%0<rSjH0v2ne76>@YdqXTs*aNg1hzA>S_D-y@dbEN_KE+n`CvM3PuC@Ywg;Wlt0VjK=1I%ESyeH=7?{gTpDyg9$LOvJAPvSucj(|"
    "*`IK}ZatmkIp8<VToQ7`Z=76-HMu0RoyTbQLBkdt8EQ^eCeYBNtbu&}ZR_V{7keQq!04U+xt`Y6+Tby}pt;^-+YD@CRqo3%SS#4D"
    "AIFPWik8@*)}n9U{R<0^SGVTo&BE^}1=Zg7SCNH!y((hu#kpkhGjMsf%yviXz*fL8V%3}fhV?9JEchYi8G(;@9ZUU}Z$6i`XUwgk"
    "1^^qI?s>8#9$2cq-d1|OER9>1+We)S@3g<3KFBMNGnsMX$X96|19_eQm9LIwo7+uM#=w7ME1RK?gB4ce=uXQ(yC$#?jFqeeYQ{~X"
    "`XMNbGC^S@urU;L$ktZF@k->H$Um5*Sr@CKc6FfaZH6C&<?mtGX2gj;SB6!|MNcJ0y$j;j>Ca7hU%0QXz57jHf74UMbl#;6ulshB"
    "wk_q-W!bL=D2L=1<({k&pI%|U0qDFAz<vgRhg<R`E7J85)*7zBEl6(+(<kJ>lK@bE*^I4qU(}-GA=nf#v{wi5DxSRt3!FYkpui@Y"
    "Tl7Tw2G3*^0ASXZs(FjBHq(X%A{siMfU8x@FaqQF#XNk`hDPkuf8Fu<Wuo{k((9V(yTB1+=wz{SK+^&Y$awz6{axX)%bLE<ib4&>"
    "63+GvTZt$BhP~IUC1||*f>&zQC$Zg^IREU(KL6aXz7hciDd7S7K3|5624ekxo|o%-3+^%J=$wKAv&`sDD?tRhAqec04wmzR|Gj%e"
    "rSykY=!jy)W-!L`fiJ>p54;NPj|Co6kz>92QqCuvStWP1ZW-hPUgaz8nc6Y_)K-mgs_wWBev{8_r(oTfbgOwW%4}oCrgtd<C60ga"
    "0U*z)%<l>Zd80I6(-u3-VWZh~j2KkiSIU-C#oXk{fv6XuZjteUZPd9+$laE6q;YU4DV{~x6h-_u1=mfjZ?C7iW}AJt{Ss_z$FA9&"
    "ZJnkgsA_oI?o7kCF=jWKs5?8@-|KVOFC&pP-ecv&l({OtlLD)6n}aLSeYRoa!xV2jCsMaVgvamCFV(P2ngMf9<PmPkN&EPL=%<JO"
    "g7Vj>6Rp>brdG6V!K`fQl)mEwx1uiS<H>isWf%~M{827dQU)dRorDU=xG?uVZ@c1~-Sa!t=tkxrD07*j+{syP8vL!o(R4ZK7D`kS"
    "r$n_=R<zfD&)G`9DyAD@IAW`d;WWF^wREkJng0nHys%|mG3J*q0!ELM+7PB0ziLV;1RP)~uZfdc(e^B#sAwQ@Wgb`ZwdiQnCdlV;"
    "vzVySgrLrr`TVDypuvXBb%~>$qjh3ag#-s2dMn9_ADuPqouf9fgMq~kT7?2F8&_BIi0mL*SiBH@A~fkn^Yw2hw!Bl%qjx@<AbQ?u"
    "svku7jUfuaKDv;$J^f^poIrmp<~$X~w0wA-N5AJhy04E4N^gR+reszx_JGTilP7tBIeFY87t`^WT%Y57`pV&d)0J7^pp%a<dHU()"
    "-kO!=-LCG9trWLt8&chA*bh&T&u<4OqMD|WNzQJqIINIY)yhhE7wtJ_c-1y$RHOD$%AbElbamp!8GZ1a2figR>Ook<*`IsrCl0KX"
    "*OM=OsDFr%Vf#bVVds|Vs*PmVwWG6fzD7TDQf1c==4qbiVW7Q!a!5WR4*2Xv5%e>Ew3V?6XJmcbW?qx?`GE4Kw*_96V}3^$!`tQ@"
    "vu}fateg!yo(`%c_`8mlH-(fFl(u{1RqI1^5)8A{A}&3N$!Q*}H1KFqRQqxxi2MA;FW-HNzvzk6mTX3FxlJ~WiTd16_McSE=|oIA"
    "^+!qpHxqRAXaOK>eb}mbQ5i1J&3XNNaw+Ke^Hkq&#T<EwprVNgr={J<p*v-_D3+r8b~mk`aCo~6fVVlw3oNeUP{7Q+>vZF}(<xXw"
    "_|LUa1`Gmg`x!e<*~u2+txC}lm9Wo5^LieOaKZ-y#G$*M?>dg&b#iQ%)cWqE<k?{Mm(?9v?gI<xti1Dt*z#?0J><XE>6#iMNh0qM"
    "iLC*h9K$w77^7K}-ZPqd*j`89o`tIjwNBho^J2vY>7bnWEVlP_VJn})>gk21&h5V=KFMSCrMy|l@O!bIcIb+WER+d>=*Hr1GxvFO"
    "weE(73_EK*09t!Wb_c0uPW8+!yLZV%=S@0D^`!FSb=WX#p&6I-taEM$>_9UjC6%X<QiVLS>Q!~ADWL35@sv<48WJGKc*$GG8&T?N"
    "Fdf^w7gGaA39A;m8<9ASPK70^Hg26Jk5XDX9@1**>Rt|MqYB%E)u49%NG%kmm|@>mKZ%(k@G%tw-3m8(PU)E$ZeFx^zhLR9y(;`<"
    "syeOclaa2jAwS%&NX&Y7+ZfTm=K@wQ%l|JbsAfx+B3%NXo2~4RshExcN^j81Rqmj}($zGbh&25f-Fl2L9=B=rfNsZzYsr(Cldm-%"
    "2H$HWTJXKyB4Mp%?Lfe)kj27h&L#|wP7gFgC247;x{v6^ybj+&?t7Y@6bJ}doQSA^a^YX(A^^TZu6$w4n~4)uwW`hX26uZ`XFR#n"
    "fuPazO5R`Vs34g#|3v2Kr_&IgvrVTScV*veC`838)H_QyY+!hZO0p4K0m@g_sb!@o^v!d!{LWhfUYlrEjr5(%yK25<Gu5HFJczLR"
    "Y0o-?9bUsJ$Eo6=JIAc<89n4VgUop`3)qx+B&%K|!SLlUAMQ1JG%h@8hd8V@aaGUns!T<#UPM$D_j+GE%RFx?x)xQL&D_uPony--"
    "L)L}?S=e&O@BKz}-coaI@l=^HGJ$UHR8<stX*gR>H_CdUu8ogd=S*)}$;q$%X{8#q`mR{JbzA2*vwXg|<`0U^nko=O)iZMHrI-m+"
    "`D0_{ku_F`X}qrL+^mkcu2e3TeqlT*mz(9Su|?{+dv_Dc&4Rov^3ih13-U}GFi9{Xqo}30OP^Mx_Xx$ibBH6RhRi}xQ=Y2U1KG8b"
    "@tB!K0-%en_=TrZ;IG0iTwk^Q@eGOE&ns#tx(HUGL5%M5TXh0O+$Ks+JpCg2X)&DurhmGiP3tJXyAMxhHt2<b3hwV2kmfH;1I>Bn"
    "w(z^wYzO<mG=T8A=oag1PWpsK`{1wH-sJmY?t@MeQ}w&c%b5qXZ}*bkNjiPi;7%4Rxn*3%ZDprOm{*6vuR=Zo`DAgonCkoYsV3`="
    "s;5SyMq`0HJmk)Ozu&C|k@F&5cCAq}mh+?)l}uX1P>T3)dLtwlt!_I3&({b+Gw`-tALlr3i7NN@V^piEc4X3IWn@#J4!t^VK9;)8"
    "3frAv22=eFVpng3ml4^G_AxTgQY>Suk$qJHUX_4fND0_;dJ-xZ+EcFot(NRwnZ~Ql;MHdEYBP8)o55qUGo>5vgP-xad%Di=bF&$*"
    "lFaX#*mgJ96Ut$rvbPa@-QYMinHMWNSX*VbBhHIogtAQNy(UfxVC&L8E!cenxwUp`SrchPed$E$R^g<g`ZV_VPI~6@R>fx?0$CKr"
    "bbl~U^3>n<?A8yUY4-&T@9BI}FwUi&590nfx5Jf1;R^l8TNSggj=Igrk0ysxPcB^3Z<TgM^NmJ$tXen*>O;@d8*FCl{HQJ<LT4w^"
    "0sO;wEYa0utnYZUR)r!v_L!~6Nxbi?sBVt4qLA{R_E?U!FL%oK{bt3<YK|{6GtBi!w8|{t2nLn7^K?u}0^bp`{tgqZZvAt6*)Fla"
    "P7iac`&LQ3u~ZEv>*`!&T|FspOJ3^$4sYY~R@^Skl{qc$*jxFhvXv{#qKE{rfk}9xw~-pCek*XCp}95fN%;E)`YTy1I44RN6477A"
    "?2>NGGSRKFH+eE5*HwZ7B_`gG-W;(ll&eN8JRB-Lz}~q~=N5jHiO^iRxvl$r)I_M#7TaZ%s{5CV<w?HI!@bgSF}pdQoo`h$M}Ogx"
    "$r#-wYo%?<0dEnP*w8K3dAWMO+%)%^gVqJCD&Wx6S<5UAa&ktuQL{7tCGevRg4@fvxG8z&SvYXHA5Xxj*$H2-6{RqPp6BJyO*xID"
    "=n38t|EW%oLoH_LNgQQpcNct;HIw`wq-Il81C!l}hOO9LYzsA^V&TPf3IT^F6Uo!6S)=FfFy~7&k=3lRUlcocrt$3z`o+A@oJ}oH"
    "X}LDKea4=s!X)F%w@60?2haPrY$C0zI>B}5C(@{JF6y`$m(>jbcv_2Ogj_LI2b4e54UwU+oNkn6<uo;PbW5{$p$%8!`UbagR^aw#"
    "!PghRq_!g|DY+~N%*`JL%|glM13?OH_8&LK&L9-ZzR$zAhGLf15|}L*!J3s8>=Y?DDkWiDCc^pspXdDT#umk@=I$gUr0roH$8Hv{"
    "I{Wux6ba@rpJsN{{ytxqn_BokgEH&5HVB+mp>jpY5+Q@x0)Xy*bL)bhF<Day1)yaNyutMXf<>$JTnAsdWsllzMQhIN%hjJRx%0KT"
    "apnO7#C^+RWDb%v8W}gqY!1znpvqY3!v1g*Agz(RG7c>b>R^qvENXt)cZJ=+y=!PllNlrNWZ^$AQXo0wX{$*&ts*|G+ZSB*F>OQI"
    "*&ZHx3fI)Q6kOa3DpSnKh0W*d^QED07Q&L-Q25d4aL;*h8`Ds<UD@rgrqArA2-Lz`I}M3Z3K|cgd=qSIPuCc6L`sXjS(O3`rl-$h"
    "5SyC0CkTf0(92i(q(@y%B%HLJ*a{n2W8LDvhJ>-oR}dAy8c(Hmv|-ky)8;F^4x*Dcv<mNibOZX69@QGLM}~7pz$A9EXk)ZhcGt?V"
    "?r-cdzf()`kHzYq&lWvGDWs#0Bq!cNS5-~@nyN_3vAHdl_F@ldh>=?A4vNs@Y6?Hs()HHxMe+MzRI*TpxY0+I6;yRX9fC8$NevD|"
    "5L{JxUTI~XS0T3~DfEv=Cwr3np*=!9k-dF-w9;#Kwlp!H4WEf<e}32LKm@&@9I7`XfgOHV`(1?+B<n5~RzOY|f#$H_wr|X>ta~ac"
    "v2<St0X&mjnlC>HL)iCXDWuReZ_wS|KZ_+s@F2b<G?s)vJCsynpKRg1$yY_c_nzqt%m20V@Za6f7)yL#vd*lR(AHh(u*t)Adu%7!"
    "0<FU*%aO96V!21ta-u40#0EPUJRlqvvITQBc$wb4XJBQz;a+DyM$U)djT5!exf}SqVrtUn9(3dpv&hy>oSVBkQ8YOMby{tzHM>Fe"
    "saF07CvArYKpsrkT;H&tdv@00{fq~Lo7E&BdptOdV+U~<u@HC2=GJV8vN<@u6_x>_K7_bjmUCYGXGWJFZewsz#Y^^JYKYhgO}3L6"
    "_dAITiX_HD_FK9=>s{ZTZnx8D5*9w8`~2n{*DH(Qc#m$DK_MQ(r}q(zEiG(4E$uQMHt1&*=6sB_QHHq1Z)u<TmAKKC{3C9&8N+2>"
    "{<b=j?QMCe>fd$wdE$S}PQ8_Ti=GO5FB|x)Vj@!rHgDwFm{LP;4e8?M&q7ae%+o)aw}KssaMft-o*U!(Lsmpl>&AlBiwiUq7I@~W"
    "4s?d#U%pfWB1YG*B^z3$3vDWD`cexjnEq$2YbKaE*r~+p;I50uigA3FoDI)z&)g-@ajPsIrlpSxY20?1a?GNuFS;;Fr8L-?Xk>a|"
    "?*SMC`8*EhQLMbCo6EeOE%W)$+8v9=$Ciut0L=+<rE3@3_S8KGJbP+y?nC8LiPsuMYuuShD^c8<#WXT4Ejw>jpwzS8tR%i<W?wS_"
    "2>bZ_l4l9vRzS76CNeMNGp?;OG}i_9zxueC6<*jTMf<BM5{Owa&p%vWgp#p8=LkRFcywBfM`zpdFai&Bb8%#VnDTU|Nz!sP6VVLh"
    ")*^1>#C@zenC)1tgb?TsF6=j_mQCv9cT=4VL|nuLOIn5P!!`j5%qGMAcmC}W?(2+R7Cwh)9GPW?IKDiK_-YkR*D?~%KQ4N>9yK&K"
    "`F!H{JI!wemoQBw9WzcjCr>KAk~Owg;Vs}6TV=W?kWQVro#(y_SuAx!1fg#5SsCT@FD0QzdTy=C$IYO2x@sGv;R{n&qbhqu=(J{F"
    "prMQo!XbgputH}%U9k<uJOY|jhzHT>?`=r1+ZA0(s8es9-x31WvT*nhVd?;KQj_-;TURmU@r`sVO$@vuW{W0Oq`J3>O)$h%UM`l6"
    "#yf&yX0yh?$ZIFUxpiw5y4<><BIY)2wFv8`woY`gP3Dk*6>k)Qw5<Zi>t-#Z$Lod>5#df7jiPOu#f7W8A;UZxSGFM}h$;snqlTkG"
    "&u8aWym!;QZxel9w`vuF4lc^$kd8zR#bVhq8r@A*utjV+f2ZCmvfozrf|g;^by|XU4fT1rWu$gwQ+iT*=)2X7G$Ym92CBFHd{pU-"
    "3si4$a_2@>Kb7}w8y5wU{K_zG(-jiuKU^>h-$Raiu;cmw$iem-B#9CkHa*&Y&)pZC-f{DGAQvS_axHVjTY2FvW8QVS-pq1)JKgd7"
    "0+&3q%RQUh`9tA%gH@^QmDSsWe6n2F5Y{oorb596>GPS{`bN4z;OX)Ei!o7^hj)W-(3%Vj4wSutTP|!gnE|j-2xL#Kh;JLaw+m^I"
    "UN(e7F9kr;OM41>HMu-f-e9liATQ?}q(0uF&DG%zF%=+lT`cd)`Qn<%E)UO*@r@?RXvf5`6U`V|h0+&8+iE-1b`RspD%Qpa5w6CS"
    "(Y(R@zjdgn&!_n%Dg=)%Z=XD)%CC2T{$$z(aa8!?v<s_`FIl^=X7KZ97Y@DltX)KUvHnLX4TEQNp73i6ou}3ob{G4@c2a-%m_px_"
    ";JO>GuQvOuGw!Q1?tYwc_kASVlr}F~*V?O_?HhZj8q=n?^RsO{ReUzt!yvzls}2>*5fVNv9e~w%NlqI*ttWx;itzycT9-z9DsNup"
    "{KMoLQ%1=O4@Qca8qSwBl~GCqQpD448Hp*?%+#BBy(IXjKsH$5WJ)#<Y@L(MqV0D^hx}7<yO@*<;>5USq|)b~p85v02&W*eM4o&$"
    "(pzXL%ZcjTJ_+fZF0gqyU$pIFs8_pm=Q5uz)m(TemMaS%H|ETR>D%f{{h-z=7K&}xu<r;dR@`81OYu43owRP6zAx&TbV>Bo5eXO3"
    "pd5&<9Mn}IVeJvg`m|nM>ETTF=TytvV4K>p4BKle9}GL`d-X&Yds3s*<+SGUsNJTE%oxQ&t7gVQ2=O*2RG_Khl5e2d6gZu+>337k"
    "q!8G3<d&jXi-nXoDD+#hq>E?R*rVfoJ}G8-oxzW|?KZMXyL=;V6BM9k2cB5fU8==hD?iTSnX$#eyQfkqSBawaH*+8{ombj?cA&IK"
    "zY}uOIn&XIbD%MeML>i#H>>3~wgG);E*<wT??VCsa0hc47?9>pjwvXduQtuGFA~m*@wes`qOQeFx4)Bm<~WHfyj6o-r$B9HAz8P$"
    "8yatXwmUJK28z$p;=W{@Unn9%l;^7-Le4D9`7Ku5-|WwWcmMXpCUXTw0{{D<U<x6>lQ0zN!PmdP>JiN!7xR*hSl-y~%>j>7{am#d"
    "MjsMB?IZ~|kg|(z2Ny|K=z<4nnkAh~UL@*HZzwN@)gyJ0N|-dMF65)MdX%a=U3I6c?)2oHu6k*=>V|5Ss8)$;l~k?j9;!!K^++L9"
    "-AFP8(^uW7TJ_b%KmiZbouLA*I(ArHD40%HUGx=j_2^LEQ7=un#)ylddQ=fJk#|%#(n0kV6--ZE3?$63qL1uGx29NMU8ruz5oA>9"
    "sf(e!kR4+eeR&~C$1W6bs(`x+xT}DB3b?0$dkQ#Hz?lN>E8xBY?knJd1kU7?==Rmcp&ah+p}I3rcZRs=9`-;eHrlwuE_&)tChq_t"
    "`<S%45ML@T)Ez-X23t++YIM|Cu&%1l8LH12s?Qm!&pA|cBUR(xQx};UZZ&^WHMLSTwYqA~cdI$yQ)E%y=*!_|7wV20i+%;1sXLjv"
    "qlTcTTJ;p3UZU<OI``B}==G|L>XE$2`qhPm$<(_t_4Z7)$`qbVy**QJ&nkrKrJ3qariMF{3#2<xJsc{`LxpFUR(C3x>QOaqD!ze%"
    "OThgO#s3+s^bUOZm7~6L)K`xB8*)^+<lh{yg^RD?7ow}|LaxeAlE@#m+T}9i%f4f*e|C|oJE_GH62%d^iToz{S0_;y)t#=o=&1|U"
    "R4xs6F;Evnb#W*!)MzG&!mQ?Gk|@lH!mQYAqNZz-D9nk%oG8p{CaXd0s^MT43bUHziu14wg*jE2)%;IVg;_E1L{TTH=+jl0y9%@7"
    "?P_7N3x&C>Fw3RdeXNDr?b!0NZ>_U_QVDG(xGecquRCM;vEKKp3q_8eB1cb=Loo=&wb_LtM^BMM@s3*bW-fo}Sd1pC5vt))t<+*;"
    "7pcXSl1z0hQyo*PK%y8{k_{{tR!jH9(Ew6MOQ`e)g}LH@Su-n?8jjA~<WDElIhw}x(xkqlE>gu1D=b}gr>pMtXr{^71Q7BmtS)+q"
    "WSWv?CJtNes*9ew$kav6gB6wv9agq@q?#u-pYF+vUj0(pjh=dYFOdkv$X6_#LsSoH(2DJ6@{#HdW?5G$8(pRRuu)Fsk9fdeCoiN{"
    ")Kets2_C90G9gz)r!q`NCZ6$OV*J$eMBYi|h17V(BL$NhLW*4sW%Is*>4WDmWd(!5(1B(387B}hgPt7QLB9{O4u&Z{_Atq627cC+"
    "1bMHP%b8j(XBCWEE@x^TpABF2|3}gPE5pk|q=Bo#<_(SiF8}MinBT5{9J~{D7qtU8lJ=KBcp^0RzbhTxs+j#S^4s}wrW#J64G2v@"
    "XaPcOiSHGXUr2o+!GyGDq)~6gS!UELgjyh^pHK&cDj;Yg1fdZBLi9uIgW(I#$^Q|PRS-~2QZYfr<UADYOiXV6kC^5?v9$R=99YOd"
    "A?t*27NSjvH6hZ3JQ4#c#F!9aLLvzvgoQ4aIR_RZM$EK~KkX-CDe`~#Qy~Jx%<S{01O8M9fk9WSRQ``xs{HAYKOOR?L;h5#o<hAJ"
    "9%{tpAuKW^MOAHB#u)UBme=L|V(+t{dQ)9jV06ci6vB2xL2^z%PNfP-F<IQw?SxKjw5{53(|sATRl05YdsTaJbZ)e}&)3{0%xLnj"
    "i}R0PPDYns|DC+a{ytDGcr2MPMRTvG7%M69Rvs00I)5mmS{kj)qQ;Ret1Mk{<IhRfmKD4)SGIbyn*h6UkPh9(=CNzU%)cwvIhz@)"
    "qM1rV<CS`mD!OU?l@{x2&9!QVWpN|HZ~Sb9W9bj5E+Yjv*>B?&s_A?&-OLv8Yt^Kc@SQr#Z<cIaydztqshSxsWD$dDr3a=bkTqR1"
    "ZIUWH_ls4DbFA;8?w<$K9%sLF;qk7zo-WTv?2jYvJn+ZS_yj*fz8{V7*XUFL2)HqS+nB#?%=<Uyh{n8sW8S~>4_qfW=iu+TrvX<L"
    "KK>WK;+QT!a&3YC^N~OJ!0}!3yzkeS{K1HK;p$j);p!4Us1<YdQT`?R#h#twruZ3+#61Z(lFa~!pO5kf5O{)@;J*6d_r|<?*Pr<n"
    "$9r~;e|djDf8qV*UA^Qt&v|#n<EwLljQ_(yuEu!N7_S<i8>3>>|B0NqEAFWfrJE&IyStBz2b{x==9AfG6+0)gPEw0U>99+7mJ{Jq"
    "4JpnJjq}gwZo9%mVyh2B4fj5>JA4q{TL|jI=@zO1Q<DVSF;VFU;s&x=^H=GZO{|qi)JMwj-hf)6TIV;6<{v|*dreSul%NnSURVwf"
    "1zYJ@2;(sYkX+`Ig_lh`sLZw>ilx1Ys2FBeaXz9yF^YSqwf5d=t-^PLdOU9-%tP6*QtLZP2nR^272Wd8YsNa?YCENMG2yG|^STse"
    "ar0Q-W0kd`2O{-Lq{f|A$5dQeja7Jrwj3O1NDNXmc{Xe-z~d?9>5dR9cWlSya>p>+_2AP21X^q`j5;zcHVV9*nY^II{4^Ry>{HCv"
    "rw@K;p&Aj;EnHPx8o^@~h&aKy(@nma7H#RJ2eoeBbc;_p<2n-8gM2uf=8oB!Dvq>49k2a=qjZ?0Bi17ON%7OgPY*vCe){+s;Ae;*"
    "tWB&=9E7nSV8KG|V5#B&Ea_mmcCcVOShAf2SW;j~fh7f&6j)MV5lk<^kywHQu>{9q2@b=O6wgvT!<k=_s%Mac_>>f%f&(A+BRU}u"
    "_fpB3@hK@jCB>(}UY_7si2VQyKBbGdck%Wv-rmLAyYc`LZ|~ym-HvQ0PZ`zGqC9HE53u0vuqLw~V8PqF^6elb&f?h*uz-+V5VD63"
    "_RzszN8aq=C&N!4KLh*>@gq><^nm>Ui`-;OmW&R<P|SXS1s&|6gFSQ*mSgq<Ea+fQb`T>C3o`owmK0c0U`c_c3oKn==>kg^Sh~Q{"
    "1(q(bbb&>Pz$61DGEgD|B{EO~=O^r^kDmd4WIOTpKAQK@ypQI6G{>n6`|0CnfS)0L&>V#9gOGg?vJXP`K}ehrCIh@^fENw$q5)n6"
    "OE>$05X6fHc+mha!Wkm_0T#SyfENw$qJeyo6r~uk0Y+?q5gTB{1{kpcMr?o)8(_o+7_k9HY=99PV8jL(u>nSGfDs#D#0D6#0Y+?q"
    "5gTB{1{kpcMr_apmL9P5fTag4Jz(hpOAlCjz|sSj9<T^~CK-aPLy&a{vJOF39Ph9n7>z*IA;>xeS#cE0et<>l)*$N;WW_lG`vDfI"
    "qkybKkQHYR><3st)*;9`1X*!n!G3@RWF3O6Ly#4x8|(*IK-MA1Is{p9+`)c;1!Nt9tV56$2O-HJ=yC|U9D*)~pbH#A*iRon1N=bm"
    "0$t!d!hV1SbU6fF4ndbg(B%+xIRsq};Y<KQltK`t5JV{iQQDDS6>xEYAW9*KQV60{`CBND3}As%0|Zg3JhAX1=~E#+Dx^P!JdBgR"
    "6w;GI`cX(P3h6^3Jt(CAg!G<}z7xuGLb`8A=MCw)A-xUcL6vmckS-h20YSQJB+5GkKfr<)LD-}aHYtQn3SlG9gi{Ec6v8Hjut_0o"
    "<l$oqiI74fq>u<HB!WCpP9YIeNQ4v;A%#Sc=gBD~LJEnHLL#J)2<l)R5+Q{|NFfnYNCbJ%oI)a`kO*l{ZcOFY6#WFhPQkBJ@at5a"
    "(4(K=*D3gQ3Vxkdj!M9SerD)rhJIFO_yP+Ud<q7ig2AU?@bXwa1%pq);8QU86bwEEgHOTWQ!w}x3_b;ePr=z!aP}0OJq2e^<ryY8"
    "dkW5;g0rXK?5Xq)0cTIa*;8=#bRge=F9K&z!P!%A_7n^-1p`dM08=o)6bvv015CjHQ!v033^0|xC}4mo7+?wpn1TVO@*ouqFa-ll"
    "hw|+hcX{Xv2AF~YreHxSSWpTUl!67N(kBfpC<O~j!Gcn-pe}ew7d)g39?}I5>4JxJ!9%*>Azkp0Zbvpxlq&{)fF%Kz1X$pj0A;od"
    "Wwr}twhLue`gwJs%yyy7cA?C6q0CATF!lp1DX`$!p(A(l*vogYo9|#h-@%T)1N%z{7MKop_#N!=JJ{uSy1)Y8icSw$dce{HmL9P5"
    "fTag4Jz(hpOAlD2iwgWaIvKEJz>)z=1}qt{WWbUEO9m``VCe%(A6WXp(g&74u=IhY4=jCP=>y9ESO&l{0G0u;41i?-ECXN}0LuVa"
    "2EZ}|mLaeVfn^9RLtq&K%Me(Gz%m4uA+Q_*%OS8F0?Q$=90JQBup9!*A+Q|cfT;s>4JIw*k@WDB{(W8L6NE_%c_jV%q*tHx>60FP"
    "(w|Ry^GRPm>B%Sk_@oz~^x=~peA0hUdhbc!J?Xh8{r05Sp7hz19(&SXPkQS~Up?umC;jxKm!9;|lOB4~KTmq+N#8u_nI~P`q=TDu"
    "Z<Ee#(zQ)Gwn?`(>C`4&+N5imbWD?OY0@c8dZI}`H0gyVebA%_8v6m347M*ZI2kxf29A<}qh#PH88}J?j*@|+WZ)<nI7$YNl7XXS"
    ";3ye5N(PRSfum&LC>c0P29A<}qh#PH88}J?j*@|+WZ)<nI7$YNl7XXS;3ye5N(PRSfum&LC>c0P29A<}qh#PH88}J?j*@|+WZ)<n"
    "I7$YNl7XXS;3ye5N(PRSfum#{X;Oqy5ga80N6ElZGH{d(93=xs$-q%EaFnbg2d57#eP9tBrS?5=3S$a`hz!#X8&Hr8N`p_^TQ3cK"
    "(WhCIsjzOnl|{`yPvI!f^Z6u?4n5;7%*u-`Eos%^4G*^_+kU+GG`haHI{J9}>H30h`_GN^?4U9H^YhX9=;Y|+lx|HoI{oxzbn)%{"
    ";`;R4htDH%zKdH&pHBb#f*){RoR5ybot(1%jjykcu18-kzFnQNo_?yIj<1idKaam%UR_*Y9ABJQ4@TEV$43|Z{_*L_NPO8?d#2hQ"
    "eP-xJ|HEO~(=Vr2qqEWR(YMp{(+{KfBl%5l4vvpL9iN^biGK1wFFt<$#NhZF-k*LtWo<@BS0j$%>h$>Y)%fDuhx3c^k=;xCVbyE?"
    "<n%qd>APQ%MZafbG>LWei4Dv6^xN^pr)&4=<<W;D^+xl_#R+S`UjIRS?Ra$kSrM}$^4011@?y*hSyP*vqHB8ESSW&5s67P7M{=t3"
    "FCD#?pU*D7X=9*w$0SHK8#i}hzcAnFs_xYB`OI_f+0uz`C)d4<@QESLhz@HWxS5NE`>~iho;%eSbPXRT!D7K<!DPW@!Dhi{!Dw+#"
    "B&02bEo3c3EhH@jE#xf3ETk-iEMzQ1EF>%hEaWT1E2JxgD`YD~D<mrfE95G~Dx@leDr71|DkLfdD&#4|DWoZcDP$=`DI_TbDdZ@`"
    "D5NNaC}b!^C?qHZDC8%^C!{BYCuAo?CzqVo7+n{4_lx6lGFxnQ!Y*@Vkkh>Tk52C&oy3Cu7L25$+Zc&7C?}!kn?6-X%lxD`;_2aA"
    "yLV_Pj;43zoF^)AMcBT)gm*lO-pzqPeJYu9bi1SD+P!u%%LUy&<ttvPjBvkW#5Kmk7#n^=b2rW3{@>Bt|LMFv{QCb6T)*1m(Fvnv"
    "H1b{;ca@V%rlIk<!15OVPTmauHd-ZFT(cxI+ohd`c6B#d>$Fp~7B#&t&!XPSUfZi0-Yz%yX6A}u<8IZkO7Pj-(&%(jcN&GeRFBzT"
    "g&Z_Eft3#hAGcxFdD}_YfBLsJd}955ydGHtIkZo@yD!!#1r}`6`y0Qh@hRFzXm|gR`BM0kYep#TDUxq>-=^X@{^GAgVFsS-cqOIs"
    "ceaYw<zimlOb<*Xy#^$`7$jK(k}L+vpaIDs2Fb7i$uI`VVFQxGxX<ae|D2xlIlcCuV<Qns+Dt4&@84Lc8B4U#qzz;dVyKZW3{7tf"
    "G}TA_kjr9iED4#Ro!!4#EM`SMuOHPZ`q<Nw?Z<C<El2yURW}uQHwfOf!FxgQo(-M_!803t7z7{M;7Ryflj>vjRBB!grEdy6!NB^K"
    "*lHo0O}Q1{Ff|%>;~RF3hP^hDUT>JiH_VKN{rHA`Q-z3cI4~Lx;~NgmacrRn)eJ%vL209(8BJTvg2bE#NsHl3dX}oyqG@JnTP>!o"
    "Nv3X#rd_LP3o><0GWFW%x8_^>Et>Ytrh^tu2i9!rw3>-l<E%~N%xs*sd2`lry4|kdb@OtyI?Fe+HNAB@5h*sAR=6w|qq!*H#1pGs"
    "6?a_kTo>BCbDqXh`}>R7cFP+)FWMjZ>WB7xJo!=F<=PFNv~V=%K|wrepGdFBx9e<k_V=5ETb>9_r8m4DjfLDGb2h6~uLoq>SCs?N"
    "%m!Ge+sv0ndQKt_r%{YS-R14{RLevPLY4RpEmih6?Mlnes8tH#c~Vuj_P-e+y8q~8|KOwjZ}tuRADNc$xccs2y(m53gcunT$<((E"
    "S*sgrmmzbzo1oOK;$GLYG!mJHviFKOP>q64-(zx~M-Q4^mb)q8`p-2|S|T=Gq_#BFPosK@1xaTe6;KzKA}ouiT-5SI;;xMm2SYBj"
    "x^Kf@<x>h=-nOBgRQ-W0{$%#)m<oP+KS1MmPnWU%3F_WOSN;nx!7rhbe=a4*M<>@ILPl~APuG+Eb^Xx?!ljLMAp9H@N?taFtYoy|"
    "4DY6dsWQw~%0sea70CEP81h40be>^uE{_#i^eVcr!>>>tOHz?jIOm6k6Q-K1Hh12|!lf_8mt#tg_yoUQ`r2MoP9+gLL3cxXaw7EB"
    "R2gQfeBA06E+Y~<%Q<<4Am<TMfdUB@%#TVL*YKQ`cW2&;N4$j&;9$_ku+CU*4eVQIWa~01p+TJ%YsQd@Rj4-1o-3c+J4wUCbwpG$"
    "l9HDXtoVDCqQoihR29(<mUsHOo~mM{c44QUTXLkXtKD2PO4YOuLaN1t@e7m$S82cfsI>YTM3EJv8j3zoOj>=Qt6KW$5ZOQxBNAMn"
    "<Wz;t@JHATGVV*-w5sZrw`k+AW%|QN32sQ22~j<&VzZw}CTdj|oZNpmbOw1KXqE@O|I>ltCyYv&sQIl8W^h~QgY@iTJ_STp9;}j("
    "`HK%yDa-uH%n1HZBk&Y!=EVz%Qi`ZrXxA^qcO!|GuUwm$7&6gTaB=gB^*mn=Rfki)N~nU+M%++r<E=4DM6^Z{V`T{N<EB;FVll?9"
    "!SK?P8a2}f3oeLqwy>PUC1$C~Vr9NMv)-J~cw}`DWVK<7mcN26rse%&sV1RzjIDzcCAzxSw(2jX$%(5Z`ukw*AT~8SyiuQx`!gV#"
    "lYG~jg=+J`Ih@Jsbd%d15<pS4zdW^o-fdqz$G~^Qv&XFjug#^6D)2mc)9sLG>huZ(4(*|@8x@GEy(z3-1_++;BWr7`FBMX{dJV1m"
    "7<*}J6!&GRjOKJyxfS0eOkCZ}1|`#G*fVZS5zS{y@xc02e`SxPrmvMM$(+KzNkfle+wq7q%*Rrcp3`h5m5ZsjG#Naw>XkxuK=+Dr"
    "+@vh}er;OTPfNRMB5V8in3ceI%2#scSjmjc5{4q-k)H3!mj}rz8p*U;vsLZmKx#%buvQDz?(4;TvZy_4TouVd=xo_dH_HRs^^!H{"
    "Rp)Vf+EF(VsZl_&$`^Xz&mXEc5NS~Bgs29M>OTEZuI}@-`flrN*RY~7b?vH{6%RZ|<BEi=7{`jwNlKHiGI1V+QqsEXS_3=qq@<<i"
    "z|HZ}U#VWGfHjC)FchD&T-@e$jq!ZtRiGd8hhpYgW2IT~vDv)wbA7T{DMIT-z4dbLMzjJEz+il>?W9e+ZX0uMsZ2a%{Z~mKs&?P5"
    "%3OrC`LR!<9^~>eyW*_*C$eWJPh-!viXWP?gEr_xU0r=DZbhYDQ-t7Q{fy9WxeZEZAGiF$o~BXTdgj~I9)FA?=*}@ts8Tq2p3rkP"
    "Jrvl0E(~t(;XOsqf4>6hW@W~siLzqRGvB~_aXFsnstJFIjlUCFfZe8vEH<juI@QXL^4mCfvOb`0HDWsGifGD>_M)kw{=aqgQ-6``"
    "ZR=*&4Qdio;4Vk-8O|P=FSM~4v}7NzeBt-u3)?U6s~S|Zq<jlJPQ0ax`N9q$(I3C;bx#-UeYfkTI99{_y*w4#X|<2;K=YjqP{C~~"
    "bfN5Mes1imK4bG!p><EGT$h`Dh?0;9F<xqAQa24FDtD@xN%iqencA4~-kFKspU#m(<3A*&cHRoKrJ7ERX>QrX1hSA<L@NqKj5(2n"
    "-<O=<V(0es`yCxdw{ns5Iiu)oa%Q_gFub++G8a$noZxPKwesw~eJ|nvvXUK~+9p{YsDjZz{#v`XCFReuIM6%1GGdZFlR4rWD3=D^"
    "kB64;)sCOo|EsAAU-l=QuUk(ic@FqZGna%M@f#;sVoffIZ09kWebBH4M~0e{l?gO7DQh5Kf7|+b+2w)Ann8M}f3ByswKjOnE@-az"
    "*fs;3Se5&74Au%Z?8osUmZBv#sI}<ZcmKk|<JGOXd9(04N<p>v{Z(Y4Ug3;bdvPvV{0v;4EwkOxI<OTmj9B&NzhOO#8W?^^c}CzP"
    "UdK}Z<(toCnIUs)r~$ynrhA?&i3gTyueX(6FH7T=r8a-5=R57Mrw{VV<4k6pIPz7R$3R}^f90#A+2(drlriuh*~(_9<6wo=IJ(m^"
    "(5?yW17jsCftqoXsD22_qAXO{2y6@m9kR96aJ&+^Ch`v^Y1YN6s9hZ>dz;}0VflL)wi$7v&y`_Sw9`||Q}2Sfb^3Et-WTqxYwv#3"
    "*WdIMF`aj5!|T4?q-{&NbXoSR0m>oyMY$(y#HUx7ZvZ;41F)X~;Ng~h$%@2=gtdk%a0}8K!}JL`@T5xAUp8ZF-50g!cnCH{4DHoH"
    "yozV9!2+ib5-6~V<`zAXzQHpY1pt_}rE1<Htj)Bcfry6AC*W$;GK|1DelZVUw4o9E^j~*;ewiqKi}bo?`Yv$97&=+39MH4?12Ud}"
    "aer5M?6Rh>v!YOgv4pcd!&c&nzhUn+YeyQdzTmZe^+{~^CC)!Pvd=#^tgl2sK}vXlzR#B-qk&lepXcSe-hz9~IXb7Hz$`Pm(@GG5"
    "ZU_Q9#ir%F;D7HPQ7Qdl6*{84wHb`DeBg_)+5@jb`(uH}RODE1zLfLHW>(2vty>1UfLHlSd!}}bKebh*o~m50gWu$H+bLK#Cf#aY"
    "j56DpvFTlkK#AiYd;rKZD)YO-LEb2x*tEqCbJ%Eh9U}%+_m#3WGMrJJ9d;n<MW|b3d|(@Ot`c&$<s4}o97>935jI5;|4qSlQ|sI7"
    "sjk^(-)+AH+uE^fHfLL>=?JPC-nKi_@NJCQjV9{O4)*u@9QMmd<k|OFIWc9fitnVr>f7evN_3xX*!VET+s=v9?GWMd`}0dRER$xy"
    "+!J|(TXNDqejxhk;lH5#HA;f(<-w^HZCfxaTRNrh_`t2G3;KBS-EJ8M1R{TwOO=#CiF_xa0x~Ylz0cdO_-6O~4mG-w`3K5eCT(}J"
    "xSIxlt57&yKD>nzmBcAg?UWVm_1|;0(yxl?Mi`FR>S8#}ZgeeOD`e(>LIy8vSyznt<%@vP<D@o(X~wUbQVIbFSjubSWLC62%O@%t"
    "NL-o6m3%Ea8np@XdE6`}YBV9Jvt>U2X(wo~A#+{gXy<61*i<3G0f*j7vf@W)4SVOPP3&M`v4d8jK+DF}l{_Llh!z$vM4t#vx{<8D"
    "^*f0z@6_|?osTAno_Ct+2N8Z_hyt*WE~ITwKiMQF&>xFAPlYipA71Ct?>Ud|>!X6wn;@+znbnIu;PT|;NnT)19{0$_bUY^4=Qy9f"
    "a`@kLWfnN-<ReU;etNmLW@UM|t9xTB#Vy)~RCgNo!xQB5+rf#brfFo7vs)_;E96zRvJ&1!dyW}iwT&6osC|_3=U)+Bow#vEA3W!Q"
    "ZwZWg5EgOv=brkB11shA<VzpwA0lMf{?K&Txn;U)BiVKB=xm&?(a)Sz*)@cDn&){KXs@3fl8=Z3K6_CF{mdV2Wvs#(S>Lvq*W`RY"
    "puFjAfmh|2-_gbJwmHY_+h89nXTy%CgDMIBuA}8mA>{<6?H+m6`VgH2!z{IkOHX2Qng=TlJX#dhzT61nKELtHcc0=fdg8Ptn-N@Y"
    "lTBlyKKGOTCslJg5tB~+ky60T1YJE^00>(jwrXBfhRbtvUO%5)3OfEg)%RO5M_wYRXd=RCX*Y7{PT4JrrRcuhP3tEd-Yx^+Z4UAR"
    "i>o*kFmvxZ-FWVF3YHH3b1jqsgTUH;#*R~VvPF2SQZz&*>@(54p2s4b@PPnv=&t9xj-z*-9NQ(ezB?&-Hkkcobw`%_zydle?>r&4"
    "d|O-(`LA`lriMt8$U8)0Yd|N*u#FMMXx60njHVv8*U`6U;VMF{6L-|SSg}DmC?`IP?LA%C%BQe;dZDRv`|pTP@>qQ-Zx%BAUaY4b"
    "y5b@WWkMjjvAEmJecoKHyP+Y&&RP$E)}E5xL8_TkJ#)+MT{6*mlMYfnsr+~yHq2UR#w9)LoZA6A(2Ph)<!Pi;A&;zjRb6TdD7#ZU"
    "B~*)s1jsR7^49T2l)4&B$M){U)WA`~s)g=GBo3ofVTr1ZTc^pRl$MT%v|75lmqXg9!Zu+wsGUDj3xz3W*tgYBVrB?@OvOOA!cCr2"
    "dS-^37wz3ISbA!&3O|{uPAmFkq^oPl5BDn)v)<h{M)dEwfYr<L|BDK$*^;G5m%!&{EBj+ArXzsT8}xFOJLs@<HBBcXO@BtW9wUs$"
    "ZCX8`+p*zV@+9WuYmJA&_Zo>7d~df%SZi535U?s_vGAF*34^241I<uLT3V^@BYH8f!?%$8o@OTn0s<B%A}XL<_!qedfUl4%Ul{Xd"
    ";zU)gYO}n--QLw1PwsReX!N|2_t!cqNT$p`kvaP5G=%4D)2YW@+4mX>QSl1(&XNrq7#^aMY{XW8@|AUJSt$yA^PDWd^Ok_uCYn_v"
    "edqG7nlIT*b!aXRBCLMev(8|L*Ko>lsyOJ*F{^t<4|&cYb6(5>HYFa(suxKxd^yaAdyO8A3s2f14y#RE)$_Y5Q&FoI5tYTg-WSg@"
    "&zp*_MO9`q_w#(`*mB8`wP8ROwjA<%zY(3c)LdIURc4G#pqo2Y6-8be&X&`SvR<fb<Kxyj)0<Xu@@s!usYb27E7oq^*7?mWpD(WY"
    "gJQF$3dB(LjGTHYW&&0I*jRaFjTK@Vud6yYt0S%}m5Zfc7*EROW_fFDk$Udl-Gp+pATNu2v|RFnJkthD5{$?wYANp0rxocvLh<e#"
    ";)tmsvk=sjr>gZpcCBPQW@eE9=wd5=;i(k(tFQ~#S8abhL*n-HirR@Tf>me`qr3c8oj?({iINjfzleTXOecWppDt+AI?C_v!;_f}"
    "dLf{K`+EkY`3uuPbDp^^{H`_I!9FkzAbc*m#rm3)KB3V*_-nQ|`M#L@pp(Q@{qFK|<^k>7y`*=NPG2>+lf_DI8CP*z*(nm{)nV|f"
    "kdHt<S==qA`u=^Y$-1NJsnMv>Sl|v1xpUv|cWXi9yhxW_Yt)S8JZVKGlNK?QB0ikn2nj~3+fKmqHA2t~ye-$qIgVSR%Dw#<)vBr;"
    "nKW4$*%YWlua29KrEasrb|;v@RDXlm)f?euM0TTnjLfqX%h+mUUzLDYCEyoQ0`{Dqgvy2Xl<R-1CA(Lq@oF=8wHdtH44%to@R;mO"
    ">BjruXMFCSuJilcY{si3^SdUt-Ocrcau}%WZ3JI8I8IIG#mWxWR+;UH^WqnwEE9UKiBkgDy0lLVcHcm5t({udMA}eaI#Ie+IH{;U"
    "jXl1Tp1HhL@tKD}7DX}LAIy_H^|w8{^#f?yeF4LJI-eAbb7|*;xIfPAaAi@rLO=3W#Vo9&ZZq<u$>G$K3)l2prCrf{qY)mf7LI}X"
    "(DU>Lo7p-)stbtF*@<)j|1cg)bTt|4JKn5Sp~#LsW-D?M@B1pMo8zn~r2MBnmSgS9o$`IZS#h$O<IBtpb3GERG7C6@K_%`y9aECP"
    "cZ96J!$hlF|J+`-OYE=H!<_2ART6J3RfEa8Iu}`2Ps-bp*E)d1+qk?Hw+nM+PK!JCR{p7M<;t=sA^~h*5}xR7qz0<r3LIx>ZcTd<"
    "{=R|!N)`*wi4ulH^p`Qaq#LtLbgS%5o{Y$Km7qY0i8rJ-M{En_su2qhhe{8ycP`Yqg&$=iG*@nJ>pmYf5vsJsb{VDW{^eqMlCSe{"
    "ue4muZjNW?Th+|bU$|s4Mt8|tX`6DuTf`+cbc=OfuHG*<&AsNJbpfjiI5c(EGK+(poY8I6?2La2{3wIq_Hr(6N}hQZ4qWcX6EJFa"
    "!q;m>Da@efdHHiwPU9$gf_KD!s?+08iy3+nM;Y4P1)pTiB>xAg*%Z~lWOt%rD|Q##LQSYxcrl$qz~RY6^0aE!=(#)0`4UZJHEZk_"
    "#m=2+d^>}FG4C^HQ_E9Yu8nS=u_vl9$@uau(ow;|^ZqTHNb9Oja2@)IG%B2nI&Q{gbprsN)*=}pS4`Cb<qvg3WGF1B8>Lw}O${C0"
    "((GMm!<D$c!EKxsxV>5M^~Eo#?MO;WE(-#4^M^sRP_p?zkV2dN$BnTw2!*om^YE>qn5DG@W(!8JW~Bu?MGB5eNf?)jaDM;iIe)vc"
    "MX{>6I|&JCdsxS@o5icn{=FDQf_coRnH{yi&)4Oq7XHtm%sQ?O0%ujIToJNF$Y8brpu6APx}axF)>J|PXc+@<aJ_(F(JDRH!B=kC"
    "qjp=-nlt-y_2*0Od~I%=dB6a1-?A8)gCvbc#!WJtL-Qo4GFG~<KimXJYvitsLra4?SYs`VnqT%^VK;E^8XD4M#z;I__|J<JNX~fL"
    "YEn+Ch!5-b1y_Ac+mLp)hlifRH8m~;7x#k76mxQ6^ZELGY3Q4Uu;exrel$AVb6(uWG!$)DcKfU8GrK7QweZ$XLt>PI#zQFI1l!uv"
    "HAWnf(qeB`rGSFz>9ZKbre^L5f+0Qh@>M?RQCAZQCv7LT!ba9uxA?CiVXX2MM8&VhQ>h(om^JCN`AV;Y=;RHp!h0Xxfc~UMwMOib"
    ";oK20iJdIk7;Tl^wKA;x8+**})KdIovAXB8MUPMl>8K;giMP;IRa3vFDw1++Zi}V8*h3m(q?WpaBJ{YL!q2sIy)}GM{Qeh}ER-Q`"
    "^igF6Rh>|W;EZrmgToL6S5=-@TAAln$Sp|<{o~Qep5%ULk5Er!Z=W8m^qQS5P0VM*XCm64-*q|=K`$tW>di=Chu_tHSD^&Sx{HMs"
    "kP}9rIV`yC8*?k`o=QqA-Pb_?&m@=T%MZd3_PtmNDKyO+bhr1<Vu=wvh%X6^CE?EwC6(AGTX=8sRnhOgXF9|3f2}<HclR^K65p4s"
    "GwUU^br(8p^03_=+ex-S>+s2Pq%5dd?$NZIsLC3#!43uw2#1Ai!CVbqrg!fdSeb6P*V&Je^Wk^nL~V5L2L7&?nzXqG9eKnovUL;Z"
    "=B`c@O^!gFR-0<gZcu%yl|RBs+o1uF2NO2eH|*!0oppFW<H6u&H3`Tb4-VtlK^#Ub#2vD^H5;OA4vueyWq_y;AugBYoEQI@(dCER"
    "7#vjbl0BFjB6dQP?PSLNPU3<hiLsFVmTu2_*SDwJ?KGN%g-_@{zd6VC$|5-4qnl+=h==g$eFS4m3tLZ1yNrho`Wb~eA0us)A#U+o"
    "+Gl<xZnP!;h}&$&aG96Ct&U`STOO+VcU^v-_#d-VZ{^;ir^4RL2L7s;$P|Lj8+kUS)X-Z)y14nX&{G`q^iSrkU`HZcHCnsp#<>2F"
    "6;af>v0(M$0u6-)p1G<6ogw&_FV%pE(e-P|hF0l9n~Ivg)Pf48|5@vr31$v<D)BnF>*BFu9G@j;!?W8ncL{XdDvO6{>7zm#w_T<j"
    "v*_xJE{sws4R$6PnI71C0LDN*kAry>E3fJ1GOuULeEzd`$D;AE<>Ea+bAnvy+J&|~b<Y9Mp4yxHP`Om%wMNkzcV^N`6t`wEjZ90+"
    "&RZ2I^{h85i7%Pi*GvGyK0d$XSpv8fP;IV>%nSL9YwHZnb;13wJ}zd37q&^!{%VQ@ViwHv57!r=WbDs5!p}DzofhNK*>*gPzysY}"
    "92p>{Jl$!Mv|P<ZGy}P{h}$@EA8QU~J60<p1iFI@`^~9klREj`R3`%w7jeOoR$=?FO@IQk$#DOje|v=cI-{3`&mkH|W|<+5FV7;r"
    "T1C^fjKuSgiyp2=4b4qHpZNVw^IO3sOjAk6j8o3ZlZvlojjdI93%JErnXU<>Qzvfcx$i<2OWhDbs2hA%MmhaUN$8QDTdVSMGpL=e"
    "+Qw-3!qnBM${rCqtr-|-D5HaLNMJLp&>2rxY=be6fF>2<L3H|i8xrhxMVAul)LZAbgn+dy9R5R?I)I$i<bB1~RSbE2Bi%|91FwkL"
    "qDd90?rmZd3^A3Li)Ewnj-Z&?tT8b1+KF&(-CBh%w{ED2xlLOw!n&!g6CG@mIV51k8$}>(tHANPS<C40x?w~_xYI_XXq#qn;p%S4"
    "FptKSZ3qdX%7MtJ;i%B_*|`<(-8AppM4#8KT7{s4i}E<6BT+-KShkEtcT*K?5nImRske&kx0Su1W!Q9`mY`ijeI9NZsU6vro|GQ?"
    "ZZ#v#NcFaX>TN$CRXXDW)mxn0xlz?m<$c@6ML{ILGECcag~a&}7mUL9kfR>#xIO@Ku>A%}qC|#GkG9`)_XVeS+`JvgMG2Bz%N+4m"
    "UU<uxcU`VGv)tZJcl^G<CC}_~&*paiQ25<oRVsUB_4Xj2EEhI}bqukoP_RMzd}g-3k!}!pdi?%kOjPCJ-QXLvCc}aQWpCh?3mZ*l"
    "0BjTj*;6ax+s5wgLK>u(4dKvB0nqf)o`POYF3*%V*y}mS%Q*+BkGE)Zb$CNe1;|_%%e!*ExMs4;!*gSNqlq%wF){2!Ge%aS^u^G&"
    "+77kd!+5fawedlOt8ryCZ!rIF9V+VcX?}?c!K2IDC(o$z>m8s!nRY=O6}~v_!s_Eo)-J3W{5;x)L$5t+7m;49|4~ZA;2E7K{Mth2"
    "skMdO#s09J)E_>k&^INx?uP5D&Hn0)`|6ClA7|WsABi@l&5PEx_UdN)#vZE1wCU~qY#UD%pH22K$nWB+L&b80gilKcU^QNn(?(D0"
    "NnpHUJb=H}rO}?sn^!siFuBH*QL@5=kz%HX^JPtCl+u6{@w8h;VoEhL^(I~~3H~XN4Hh_=lFb8K=VY^J`<>At|5V&ACgp-SF|HY@"
    "^!fk)?0s)<+qkm#cgfq^E+k5{?7mC$r|So4lM^S!#knX7HE~lPBz9^i#lczZcYjF!I21{d5|ub@+S5fhk|}aX4#}C}a5xj5`VO`N"
    "MnP7HJpFBIm#|!x2cmPwIArT|LCnkLYG@O?TJ@OboYa?VnhW3N>x~CbDsz@f_3gE#`OrueD<a!X-d6!GHvfdRt=Z>=Y^0ay+P=^?"
    "ZIT#?Bhnp2BV<5y+5&9?30t3nq|a*AsePTv?~YmC4%xJhWyD^SY%qMM@8*lm_OwK2^J&ZC(Mk>nnQ?-JnqtmDNT9aXRe`>OYq^0I"
    "Q{doQOutWyYs~~6J929kti=N=3(V~#9nvK-Y~s^iy}X!T*Nq3iKytf~7uw}xAUS}6(Cok$FS?6a+>P+lT0GZcameP8D`n#-+OAn<"
    "Qqy^3&F5Aw>!#m+aMHD=qjS$83~8n=M0j)4EVr4TF$U(OW&RcY7ytm+oxTj5obFCe2q==S_RX>PI-hsP-<wysb*&QH?Y(GbPRnsc"
    "G-^=WDA1Z&aMrC-yT%*cZcog<fs(Uye!CEqUkM_LmDiguiqEVU%PXw7zs1j;SARwBCQAWEXZ~wvE(AiEk_!-Q=fmG0>>JH*SIdPM"
    "vAVb1iye7S_1u(KN}phUmgTurkcyWg!%JQ$S#XCjo@ZRY<djm5^~>0Nq8Fy~u-v@pPt1H`lu}SiK`Et9DX7xIG=oazR4S)Zxhd7O"
    "kUnwqi2zbFa!z?h)C^N<L@yO(t|(<pnN7nc=7sWP1-*<Yv-vd9DO71LB}TlA>61Zbu2ZNPtTMeYc}jYzbe^%nk8VcMU~EJ$)C@g>"
    "0xKoGjP;9dn0OiK7mYgcLYWz5E+}(BnM=xCQs$B}bIQyq^N2E!DD#LiS2{D-Q=%Br%R~=%F`<--QpR{GCM6IhMjI*OrKA+DQvgtO"
    "hM5=DQ}seA3Wp-Enb>A@Xe>lisXJrp&X~G0rtVB=ZZI16l3q9sH_abLQ;X5mDrn9ZX3m#{7HY;w54U)s6dH?>$;>H*Qwj}1Nu^4H"
    "Q|6RHcrIxsl%;twpY#hKnHQahQ(c^D=TwRl98R@!s+}8vR4J$Sa2jr|7f4Z23&#X`OmN1`q?kPBlbJS#ZeZYYP``=#&mpBZpu@i@"
    ">Tinro1*@L6jd+z7dv9%q8IW-HC4RmRhi|ve$Z;y%S<l&%vt~9g;5IgC_+vYp~!Wg^sg+Z7n4%ZOGz(OR4)zjQqjwpUMBj5Ml;U|"
    "GR?_6C&)QLCNi7Tbj@>uoD<}nAk$2yK`dxE#0x>DNluhUybxqYkZJzsj35&M&j~xZ!B0Vu3xZ6voff8eA;<+m)=RZ`s)br)KEE7!"
    ">ui)8rcI2?<6q6XbC#cIeQ90@9VMZoBy<pgAgV212puJ%gJ?&?dU>0^WFDd64L}+mDn*M;yfBX{<(wMEsbM4v<V3J?UU?*};qG}$"
    "0$?pE!N?5+*-${<PYSh!V-q+1$hb|>EUL%yCWT%Y5kv!}pp=4A$}rIsWC8%?6sDIl*F;m3%)CWb3wkN(h0{wzg9(ZOhn1~9QSscT"
    ")1`hXn@V*vN~*ogH9$4;hNR0J=0lU!kbSN{QEM>E3KBL75`M%eGyPB>WOe#QOGPE2q*OGNUbx~bs!<%1QLtxpOpPCX&vgpZFIwVN"
    "pC}J=n3Q-K>*6EIGXl*K!U_gMfCI@I2}+>yRHYu<YBT~`t1&}oCpm8j_+g<D@|u>*AuX3flZTeeA+6)X@o)M6N#uW{cv&eoaOT>)"
    "Bk|wV|2~>8ukOC=yi$4>+5zlp{mY-y5t{h_)CRYiUw?7@+r?or3#O6=lq8^}0L8Xce--CfTwif8#q9-Zs79P+CRL%t0>%B5IG{uU"
    "g%iaH75i7LA8a24Ur|o^M@?3RKs8C#1XYuBqR5$=-13i_=A~NN@{i1{_@Cl+ia9IRrr4TdX^J1I0aa{Fu`tDv6cfTiSIb;xRxC!%"
    "G%ml6a<vrYANf_W05vm5@@pl(Dke}BYNg6QYN^VvWBGL~zmDZsC3-6Hemt>|E3dHVD=8GUVV$DTb4s2qZdY5M1*WDZuE6w09w~I|"
    "4He2I{v?(Rkom>xDqK#<#7<dLMyl=?UAoG4Sy?ZYS4Zbgx!d|q>VySO{_ptc?fd=d$%nu47yR!XDk1NZDOI$zdP>of25ObJ!VZ?-"
    "7D*+YQf^S=#FEBKSK9bXlno^XFWi+)HMbpL_YTseUD!Q#O_=#N^SfHijLp0sOJk=>J4jWyXwyrNbPc9j4Z-rLk)k(ovLd03s!)^R"
    "0zBAmrwS^%TwUH@uhQ45iz{V2by$B|i*bpLYy-v=b4<t*2Ges79G*blbmi70B{;XM%>w6GpH<wy2&65}er>`NU3I0+&!^(Yt~4I_"
    "b9c6nhvM(MQ~a79s0=FKOx8A&wasMvW)jd$wr?iecl1We1V=LaYiVg9MTNKjPrgY=CvT;+Apg9TAKplKC(`fx*@^rxl}$L^Q%yKM"
    "!2_{kPT%TZs$JsS0TR_?I#p>p<5U+zMm*l?2Xf#GDnU9uWZFzN@9bQ@Nw|kc_$%9c{$93MHuXd%9?9ma&!<NUnEWHNoX$|w3{}mJ"
    "oKbP&|0GV_jkHuqlFf3j+|Aq7H=M&wmlxOfo76eMv%F!C+F&=>Sc!ypO-^-o=$wBhH@nR|G_>Y0)G_Z1Hb)M^YY#wkI6Xi#5Mq)d"
    "J1!{uK->X#-QO!4vJ2H%M7<3u-g`h3sJr@;!1>!Q)xE_iGGY{p#4F9=M3I%u1DFn}1IS5zv5J!E7AUvuoB7(`L>Pj}4dn~8Cq;12"
    "221bRU=cp+l;dRyr5@sABi3icgga1b1>K6wYe70+T05n?`Gs6X=XVPg7Pn5NJziLw@IbIQN9x^aWv<{dXso(N=z)XN8WIN;eU=Rm"
    "W#9ub6={>=EjMD@)h3bMv^N6Jx+O4Rm*E7H8L(TB<y;R21170cFk!RemOl6v&#mO6K<)wdDs3FWY!!ec!lmU+eSbM0iZA<S>%)sa"
    "peu(`P?Ew>3})ZlaT{YUllI8ujS+B?Ad_cmL5c^%qrjuYgX1y6qrzj12No!nC{Dw~15mJ9Gptvfg5??3Y=%{vVcljqpfEsTfWiQU"
    "0SW^YMfq}^i{&^K%W)=_<3ucH_{Q)J2Y)%EZ(xS#3PV?L>LVVi5&DFWY4VJ&Fm#2XD^Qx}I2#fVKtWdu)Lx+W0<{;Yz0jwKsJ%e#"
    "MW)N?qeePk)aQ+O019e{N?AMr1+^Etb|4Z5^5Ov~Kx6?#mS|v!29}vlEb-uYjPR)N7~`Qp;|M`K07dV#HC;vnp)D2<KtTgbG_XVi"
    "p*|K5KtTgb-9U^q)X3riC=5^-pfErw0Hpww0#FJ-DFCGalmbu+Kv8@!=fDI9CO9y`fe9R<h{p(z3J+aQ)jmS;5sHsce1zgSdJ&Hi"
    "9u*#AJWw2n908FdAaVpmj(|uU66O^us!&mdiYinDb+>qc6QZID6;-GR2Z`bVD5$7HMHMQlbVZt<V#F$pScMU*Fk%%(tip&@7_kZ?"
    "R$;^{j97&ct1w~}My$e!RT!}fBUWL=DvVf#5vwp_6-KPWh*brklz>tKN(m?>pp<}80!j%eC7_gmqJ)}!4784c)-ljJ23m2(BOcHk"
    "0j*=8bquuPJXSmaMGM$K>lkRoVS;!7iWXFW)-lkEg9q^d6rgnsw2pyR99xJ7pa897pmhwi;)p{$00n3r1Fd7A6=xpe0VqK07-$^>"
    "tvC(IC&0@Dc$ok%6W|3_A>uK@qrwBi7w`fL67c{O;AH~5On{dO@G=2jCcw)C76o8L42+0@5iu|#mTA)p*g1d^F)$(qM#RYIg3K}i"
    "1(pq9M2yU_P?0vQ&}J3ds6wB}X@d%FPN9t{v?+x)q|jy*+K57%P-p`RGM~^k9NL0I+iz%-1ASVhEjP5?hPFb`HXAvah~NPzs0hr4"
    "f!Q!H8wO^h4~7|-4Fj`bU^WcQMxQ`3a0CX9z`zk0ID$S^X5a`69D#u&FmMEYsLa3-7&rn0M_}Lxbh-|Xz`zk0I06Gl(5KA|9D#u&"
    "uu|_%_5Kv?1ifaU*9`QU(J?*R33|;yuNmkyGuBFgf_8GWlcSyHAYVZNfoCA_3<REm!0WSh1_IAO;28)!1A%8C@C*c=fxt5mcm@K`"
    "K-n26I|F5BpzKT^WP-9YP<95&&Oq6jHW2}3XQ1p1l$}+&2J{G&oq@75P<93a$Up!Y2p|IiWFUYH1dxFMG7vxp0?4#M3J4$r0c0S6"
    "3<Qwr(^L>Z1_H>&x^|4aK6wQJWFUYHB#40oF_0hz62!D&8b}ZW31T2Y3?!%k4JklF3eb=OG^79xDL_LC(2xQ&q{wvfoa{010F)e1"
    "azKH70)*KD!fXLywtz6JjlBv8vjv3N0>W$oVOE=gi3gxCK*8BVrnmFh&}Z1vXV}zd*w$xI!emgxWZ33s*yv~2>SqO@z`!Ca0i^_#"
    "5>QG&DFLMfloC)%Kq&!5+o{0VBjbR=0fhq!2NVt{98fr*a6lOW$_P+KfHDG<5ul6!WdtZAKp6qb2v90OsQ{${lnPKPK&b$w0+b3+"
    "DnO|KWeg}|Kp6wd7*NK5G6s|}po{@!3@BqjnE=WJP$qyf0h9@#OaNs9C=)=L;FKwY&IXef{79SmX(PXa41+Lf!H=|YpEm8&hJD(s"
    "PaE}VlRj<Gr_K4aF`qW&(}sN7j87Z!X%jwez^BdkwDF!c-P4A9+H6l7?P-%eZLp`!^|Y~`Hr3OHdfH4+8|i5iJ#C<;&GWRKo3?V("
    "Hg4L&P20C=>o#rMrY+mFU7NN~)7EL)HceZmX>&AfjHXS|v>}={LlX}`;ZT67!Qr4N92A9vqHs_Y4vNA-Q8*|H2SwqaC>#`pgQ9Ry"
    "6b_2QK~Xp;3I|2upeP&^g@dASP!tY|!a-3uC<+Hf;h-oS6orGLa8MKuio!urI4BASMd6?*92A9vqHs_Y4vNA-Q8*|H2SwqaC>#`p"
    "gQ9Ry6b_2QK~Xp;3eU7&5t>C%6b_2QK~Xp;3I|2upeP&^g@dB-Ob^ZoP)2~FC`x01(29<!6e9YrcDDir9-*xKY`6;3ftP%w6;c&8"
    "r5~hG^AA-d$fJ6BQ77L&lO^2nivu-j<^)IHxek_nd;D&Cc6_?~_Tb&wak%V1?zMSG7{Wi!caNs~yZZ;>(&0h}@7_<3KOP;Q9ejLq"
    "K2?XjNZNgO@W03Ml=Jv#y7zJaK(udmcDj2ueSiG%^gy)qUGsHzwtIFy`*?DCe0IEdd}KaM&vy5Ak7fGa!TwbBY-W9<a=YgO-1MI^"
    "ulV}@;B<O8-P`?maCGoy`g*GS^kQdk_ubyX(XMKz{CWKL{GG@rYj}O|?m(28?w(F1h|`0;^V8Y!$2UjEvt7TH{zubl`Q_j>ni)$s"
    "XtC3Lh%T~r--%(F9emt7es|XXdb0awmuhss9Pf()qWU+gx3lTlIU&;^`Sf6Ray*lWY_Kg=(G5O*C?SL!&=G{AlM?H)r_<NE`{L!J"
    "H3oKbT!fg}cz@Gv92PrbwJkf&4<m=411<R;WxvM*hB1MIqDeyo@0V)fzMWsT%y&!=3dhh%kyy}J5Lr-JkXg`K5Lz4-DQ*j93tkIW"
    "3r-703qA`r3oZ*L3myv=3l0kg3;qiB3hoN#3f>CV3eF0~3cd=q3a$#K3Z4p<3XTef3VsT93T_H!3SJ6U3Qh_}3O))p3N8vJ3LXj;"
    "3JwYe3jPW93GNBz3Em0TDLJP%MrZSz+tuFU;(GO<V|MK@BRI{AKQjJ@byADGA3Lwph08eJG(wg_KYIF@<}T{}`L6U7KiJa40<n8}"
    "vsg->C2dBwEra1lo=QK?mVmk%^gjBqQ{=|d_Tsu$czaiGWYDsJC7wX8GZxO+$OOysw0`-Y-IxE&UQRyz&raLKc5k{baG4Ce?1pXJ"
    "b7_w>F>6>^;;;Ng^|w<h=V`@q?v`U&Pr0U<qBP4)X%*h<<S?mLQEh1oUajwMT_+Zug$q;A`1<TG=`=cT8jToU)MD{#t_KbFV2f{a"
    "Ic{T~z07j)&+cna7n}ac&}2R6u)1_}JHJCzu+B2&-*_^oD^@40)IYWB6#3;$Aj<j*KU~F2roQ8stPU|6q}$_-=FOkQD!N;&mL`$y"
    "xIoGtAY}>=-UEcE0I7O_R4G8lJwV1OKqfsvCTZO%hj*uJb*CKO9UqAD*XBYAwEl$$T98B!4C_IQVne-n5n##(fH9r=qL;;;vm~^$"
    "c9H&RwYr|y%jQ$#txtSih+X-W4D0CEYMM#ei_YwYpS|qNUi#U2XLjyqA9rRS``PpEzUHR0wpX>Ngfem&o+4l)k8KU$%`V?cFUXvN"
    "MS8))DOe8S^maj>UXVKlN9hGet_YD{uyP8H(+iH>aU38AH3Wj<p$w7FoT39}LGDh2e86z#r6+0)D9Sx)YrwR1(Nqj5T6jeVps8@t"
    "R1T4E-C9QjijLf()qtXvH=D9SGtn!|hZN>+VLqg0p0%1itldrV#b$F@-(TN_w@&-Y+oq5T*NfG3sbV=vA8V)c8!30*&8@T}>Cw{q"
    "{a$Upb%Jz}_Gi8MVtt=oe3{?WR)X|jI9<y7LDGMp^0X*7?P7EG_lun?=@X4S9iB~Rif;tnH<Q=bouCI;a);<T25dZU)@#R8XTT+="
    "6PJNfWjWjHa=;rQ`G7-7as+3+S&ka5pdr#_DmiZdTOgwRBg_5}dkcY%3-w2PDBLss{@LTx%T0*mEHUT>x5t5XPZ%>eac}!7Z3lF3"
    "LR&gMO}iZVsw<%u23u`UaetmXXnut5KHuwK@8I1M*VL7lOGo^40;za8!wyJQuHzGRLrZ#Jv|L3Z)rW}Vp>}Rc_w%3Dm!a%B+0Whb"
    "+V8t3j(PVFg(yjLf-ZB;RuW1_e!Ykz-mg<42-=;;z`pu^9^=15+`Z(;gWc=?eOJiAHYR7g`)6H<Oe9&6rsvyh`jZbt8#mrr^pC($"
    "{=6~dIm7MtFz>Q8<KfmwEcqj&P^Jgs&>d-miwtvrc&@adTTc*COLs+fvzCX37eXl6+}}iJtmL~P;+PVDB*yan_}Bi#ZiN%^y>$2Z"
    "C=cAfb%lj%iXpdoez8OnCy+#%;>GgbQ%CFrFV7bvTw8Ds7dMB|U`DcpouLK68kxo!wKrTZTjSM4K<OH)%lVyH>+?-l*q1E_HMwp1"
    "1MdzILViXTGBThcoyPk}D{_;GkKGx$>FeDk#UXWLHceiZ?PwxR$n5@bP!z7ZGbb$(j9*8zZ}R9J2W5rM2*giu0-f0N#KqN{aKOqq"
    "9uf->G7_`flROkWv%3>M*-PumkWwZT`G7JlVjJ#QkU72zg!@s)hMHu)3lc;xT;Rp+XNL*vV?8(C-|fFzdE_~v&7Hl*y%W0(m#ICE"
    "rZ#&ZKbx~xYIVx?Y!(wfbksxR04*N)Fyt;R?no^V2s8{J5-3^*P7H)`M8rftb|U%>2VSvIacbsjCtsb^=W@QekiL3CF+g=yN(_V$"
    ")V=}k)S4o@Bnv_*YK;zt(ML80P>WO|(H${Z3g?@B-JxeDR7s}O+{-t7$Vz&SoP;zV%`Dwp-P~T!Ws_@xz?M%MH;U+d<Blx%+EHK2"
    "`|_PxHunPcvI;?~*0-xQt#QjN!Ok9tzE*fU)_;?HuHO7r81EmnSAqTFBWko4`}P#VE)98XI7$k;EE$N)N^BMC4Sair!n#GmJiU5&"
    "TqFnHu5=8zQLL=iI>(Oh`HLb8g0UB83r2XEhO<yuRi(Ievfzs}LGZLFdP5QpOcW+$j+(+7#cgSxlNm`Ul1^+A=55*B&l+@w;?KBQ"
    "2x&1jRU~h0>qn~I(De1ZV7XH`Hfh3RICMPH4q8$%8lKZ)CM{N%(WrB<sB2bAr~$T>Tg&Xt!|#W_W&M3|XC|_xl}T9%f~I^3&K%EA"
    "l^dN>`LeQIS;bsjdGSESrok=M*sKHv&v0fd%&p(n<K@Mwv6N~{pe=wcm5pmQyAw906$MIjzG{1vZTpyYVq+Rtusd<ruyz6E;kNO0"
    ">)@zq)1QmYZGA`m_Ri`ZZKsfiPv_V3Z_@qdCYaL@j*Xm?p^cJpvbxjdZMeOzt!z6HZ^Pj^@M&)y*nrpqVUwjD3l`m3udeDQe0;r$"
    "?oYne-{#kmHMVerdG@QfzTWMxHiT$9Ub~gYy@L|Cmg4l*H@Xj-;yZJ0O)9=%XkU$>P*}#t3UdjH{HH$X`=*zd+mzOte}d!Jr#po3"
    "!dAMhA$$}9X>{{$ex+h8yBq=^n{NT}RjL?m>To4LY-yGZjYR*DsPRt`zTQ)T#r0mkt|Agx{+9_tuPh1LA=Y;<NLv@4qYm8Tli9MS"
    "BC?XOr9yv@dmkq{psN*6)(Y_|lX0x)b)YFV6~f>qP*k3tsG^P>{<1A7#si5zG&Xrtph0mcdwcE16ogN_f`@G02QKvAEBHsO;D;~7"
    "(<ZB>eE8V$IgbWzmP@b$i2eC_uh4M#;#ZH|N2Us8Pbab@N@GuMQ}bD1X)bjE;n>~D<j>g;oI_|gV8iEZt`*KUC~p_Vbt?6oyFY3!"
    "DNn&pxa{yc_w)51aCD#PbZavLLV@3aE?WrW&enBqI~?r~IfO~=*~^xu#vk2B%jH8S!y5Wt3P2v72{P8bZsq0b@l)Wo15u<pZ3i`o"
    "1v?0FF?A$IEv`MSnnKY}JeMAYBDEU~s0<~>enng12U$nPjHPULc<r0$2)K=`;2sb+N1pAyI~_20Y}^C(SsUHJOJ8MdXEJ%(w(XAY"
    "i|nmdJ9dLN&K>y3Qc37T$mGVhGYbn-Mr9FDV9->>-HGowUmrZ3^f~26OW)IV@uPQg<=*7dz#ctD*KaInog)*PlSW0`H7T1+vGxwN"
    "L-Zq41;bU@jsALf*=UnH%>We6?H2oLY8NV5uBSjXdArScp2br1*hgqB#?%o%G4pu#7VW<>E27>0&%%)G2zP-6kY*Mq56blcwAhN?"
    "bqIfsf~`?^^eieB{v@7LpESgfr>&L!E+6SIQ|^|*$^iYJZJx3YeDI`qyR0^iSvyId?E1c$?_rxsdyqHX27Ne|l<Tfe$$3`)yWZ?x"
    "-(TI&7b*GQ3W6a(r{z@|?c_%5+m(IU-Uw2%QJ@7iNot3}EW(0yE2y2J2w$0d&~W@la)abAf_L1_H}l3GBBWt-j3qpy5JwTFj{T)X"
    "N<mvAv0UvYsHB6h_lw(kyXxi&h<hQ#Ro}Y?)M3TLwoTPNH36B8#}6{dDEwKOh+D`HudvtvWWNVsI|CrEyUHc2d|C!nCU?@|Wzb~9"
    "H5}QAc*(RYlghW)t<jblVc)f~ts3bYCk9Qnj`J3ssbeQAm3GQ!M`SXp3?SB?sCk7OjjkdKNOWXAm9G&ky8$={PC@Oh92&J*{&~me"
    "r*Yljq288EUv(U+cAcdfD>dtqN6??b>h@+HQI5I>(S)HMjfEt8j=~~x2TIiI#twC=K9;ea?MdvnCC!LCvCUuaMOy>64p`t={&l_X"
    "+PSOsf4*GYHRe|lor+B<LfJf>cB_;^LbxCh+zK|X=Y{<J_-nV?XqLbQ!kfD{HrC(dA~bv8P1pWd!EpsS(VF**<;DHA;k#C|9CQIL"
    "8B|B6c8bxp(mQw;jQlh!`=@&8TMpYAoh!@KQM;IPHoa?gn_};a9Du;|`r!4e`+h&7X7+8dA9JKRkPTAvN!Xe?7OSltcE{BiC2j@p"
    "XbutQ43oQBEa66@g-P`-L9wT9sfF?t%<FqI)hz|-tA{Vap~~cj%=s$f@HML@zpwla=O3a`?$r}#k5Ga)2gvWID#U^<9cTWOIh}tF"
    "GOUrWlQpdS@Lr6M5WIaySVb1_p|CycR!1}G-m3dfX5${8^v?hS?TpZ0VEzmt;qCD7p%v|GFpWYxB=5wsdsj2UXN0dF=Y~Q7ieH5>"
    "o;!%;x4dq^EyptYedvnsx8cu1qnqfYVo_^P{Vmu1j-|ODC_WrMet-~_rwLKRgcYm$&$U?Tr}N8ur8p9+OTcuSQFyXemzw`O5_qM{"
    "Iu*pPUUeuv_8Uc*rTl6zMF3=mwSEsAkE*hV^#xrSQg7~=p<IhCiQ3I_KI>-_4VbQ6hwFOz)xUe~=d5jxV;yE?ss3a-2OM&1kQ6^T"
    "Y1leN9ZC)c-4|N-uCDwE$w4x+cqZ~h*QA^3z-zw}+lo%Th}`*PjOfQsQ~Mwyt_-0J{?Ucj?b#=r!3p%|YAM~3TrR%-o=3mtJi2X;"
    "3Kmh{czqtvp6vlw#4l3*4E-Xtk6euIJ-$9?_2q90|BJ57ISxAI2nSC;qtx5dvb=h%jo~1{Em?=uG#dKDeK>u5gb`7L(?m~rSKiID"
    "E~~1I=M^#8a?CMp?RC2s+DDPe{wC1Wi}r1pH<9zemjQ_OwX?w4U;ETg9axdo)9^bGaI5~N@31rMd%VLfIh<xW9?lzUW9NJ={H^65"
    "y~*L8=0!esl($a~gP#HieEy>7H1>Y7m9gn|#`|)}ybjLiosdbp&+trOfk&DcUiG^de%aYZV{Dj38c2~39y?l5KU1w6fRFbyHTV!c"
    "m<_YkLvDBy2d8;wc!?*w{<SSLg0$}U_Wbcv{8>+&p=fh1zWZpih-l3GWc!}iT8&6?Xa7Wg;;x<hsJ=%uh1lk>)v}^;OrHCl|Hb%H"
    "r{T}{>c4mKCyE5R(i1RRdK@}zqwE0@a%|h~zV*|6p<iG5_bJFTjHuJXfb0Lb)r=qQK*E#3zuqZfz(KIJpYa{yw)|s6qk{C@O4z15"
    "T-$R;w~LEFmKNS^SGH;RZv5W*2d=K2;zD|=*`DivghJ?8K!=N)$URrNEpCSV=Q>@ZA<`&{4w2d#gx!Jo$_QsP8`QTKj<<1C?QXVb"
    "-BFwdyDDjDF_FRWrJQtEx3}SFW-);^(h5tQ+kQi0oX2a+;uHChQ0wUtO=$z`a^VnY#_HyN8MEdZ+zbmCcGmVSWb13NIdHCXVEd|x"
    "g*1q(cDxq3(4vkBLk%%zye%p$N>~lBUDvf6;NLR~c*}|u^1WaDmRzEe3#pybF+nAIoFu0h$$O_8Nz!Vkr?^+o#!)}<ssW-~yL}Pg"
    "Un)}PgFX0pGK+5;AM>R5d{CPd{HR+B8fK0(Kwe52_J@imDKi8nrfQ%E!48c|Y-Y3_!9Bla_ZTU@+vA=U?#uDI*W>2y`JkxTi1uE-"
    "-*P~*=VhvwbpPdn%U@gX{b&-fJp$mK*%ObqBYQqV0uBcrZCxI-zlBTBaO0+3)O-k+6T`KZPRWDSIv+dhb$lYkYWGmsNJNi7pb1Q|"
    "ifNt$y1`ZpES+LdDH>`%E*jR&O)L1a50jHQZ1-3D%7A~diZ60?SKR<7vlTZnZ(V@eG#Ye=y1i<glib*uAbrb7>mQm6JlX~RzV^8v"
    "xC<;+^pV&f`Z1X7w4S(Kd1%RY>jJ(d`NK#Jm=%kHH88Li`AC&}qy5#zy>_{fevJMQKY9I(GkcV)KGTs7b}X-&&Hq#PI2BYE=k6SU"
    "be+ygbuLzYJ)M7^uNBt~GF_X+S%6({LVmmlw*_9(&}ih?X#Y2jcXRGZM){#!DaeZ$OtkL`ky~1eD65iNj2dm3NM2Kemim0nYo|}4"
    "9ns+owq~seCbrGj=2lD^eSD@}xm<UsO63J@J3xqIqU3(u>ZRzkTX&DRUO42s;E%V!4_(GSe$Xt}Mnyklp7#YDOo~eA>ZzngWZ;qs"
    "#zg{J#B!)_<7Y#%q-C)ciLm6*{QDb<2&7*f8{*4*(#p}h)497^P}z;1{MJv8sd#NC#^NR0^ya!=uFm9#`TboeI8rE<S1VSK>-txI"
    "c2-_6zEEHq-<cRsn_aoDSgh7@!S!OXzF%KCN`kVjlX7#lJ*ltf^>n?K!Kf~KAn9xYZ?)bgSDR|XYfYCM2bp76i0s#0xh|!X<w(xL"
    "^D*T*%<0JbFs>MhlKHcci?#{o_GpHN9j6tIZD<0iuyRaq>MJ@}4J3ygx_|dY^wlFe9gzOf&f2$*>YLl{$t(tau5xwi!bB#^3_hG`"
    "DIF4a*L5f4-ETqy=sxa$!1`JSO`VgkmfVSb{O8p&mOIZ~(eI{STt~8w{8omwF0Hm&`Sw>EtzOxrseL-*mAjz_rN79=3&f_&M5ex2"
    "-K;Kco!F(t6L-y5r_fLhd`ug*Rs7gK6l5SfKOV1pm3e;<mRww<U@Fk@@P<hdWLqBz-e4gjOz4Ml2RVH{JxO#roRGF7$hDK7BAA@n"
    "6Y4Ft<EA8ZoSd~C9W`Y(*l=~a2DWQZIymRvX25OOHpV>F2lUegA$-s<|CUL9%OpRMOtNJsKp~HV-;)?TXvsbu1^KPd_^r?Qt<U&T"
    "`i!TfZ6uFxgSg4LdvI6Z)^0Hwy<Dcc(6%8JKMk=93ZxOb0+MHK?Rv~0FP8I7cq<sRDA~S%-tE`cm(2rWwhK;Y@J08S(A};fs7q)C"
    "t`E5XjkyI5m+E#7Y_E-o4RmCIJSdXWw+?TpY7KpJ4^HW~zhrFdl(20RrozGUVlK#`bsUTIS?#+WP$6Y(dl(8c<JrNuH@G?s$M3d;"
    "x2KKJ{tF>I9Q#oR^m7dU!$!OvBiTFDZ5L=^I%6+4=^Ez#`mWw>A|Qp_SbmzXrK{Zob*S68mH8wRS_hana~qg3+VhfaVY|M+oF8A@"
    "-_{qF)0%dwCt|p@#1`|O?qGw3CMD{Fu<M@Q7JbjP!l;Ce_x#C6V@9`OA_pc`&s&jif3bLv4a?Vlc9!<NVxx;{Ne1MG`Ct|j1!9&H"
    "b{#HQTj||y<*+a<Ha^^`9$UBRX9P5uqN&QTsoq~)Eo9^xSU1fUSFm?-X~pIIM${_1Drl(=a;4mPcTB>4yNur4*hw9yc$V$YmZZPf"
    "Kz|4*-ekAhF=qpJd7as%Z>4Cr<)q|{__uFjzI6l)dJ#1EOD#dxe5v_iNgv4^oePbp_$QeN_7Hc>gaNmqk|u(2LhlE~GwCO*^?rR<"
    "cel#&tl#$7-|8#P9J|7`;4!w<?#9yhAisy)fUaP5S1&fN*Z2LcmRXx{geG&>)Vb3>dGzE=E<>|3y%Lz(cV_pO^Ze67`VohXZ@cq>"
    "JTyCD4!j9%n}E-w#n=1AWg15JQAc`LTP^M?agCOwVJ2+lg)VtBDc&KPO-Th@a;FLoB6q1JXhNmtSJSC0bN6Hl(lj$`Y)?$?d`U(!"
    "%^JU=)VXt+Ue3W^N_`)^DCC2T6QnfyaQ|ybVWws$FX3DecK~i*iivb*47Qt#{BVjTsc7pa%EBZdL!`8FEh`06I&c3%3CiE>;_{v("
    "t5#7*M)xH9c5dgkNs}Pe=O(+qS%|eI&Z+%-@gcsf5G?gy4$itlhiu7!+dYWya!m5*sK4ICzFrA5^ot_c|Aq2}uI8tCi(TIS>qyq_"
    "Y&@K(F#)HsQHvK(9hxo>$9GsE6fD!aHjjW#X;erb)b>e_b4$bu>e3eI`@<a>+k3(Xhfq%OQypN^1HFzol&ORGTLJEyo3ZUcbHlca"
    "4fTvgN2%BHUO-D*6iWBBI_@B8#g3C0^q<o|35<{6cHS>-mveXU7Mun)oV5itRVC?Y-24LVR7Z-rxE3hBSjCSEDN8LV)aGJwX)f-0"
    "$;VPW@r~%r(JnqlLWMQ3C|_CyMqRRh>{IRLcySz?g-`+agxYl)T(&A6qP|I1NVnT-$sCVk)(wNTj;vA`ckdZwY=S-52s?$j1i8i5"
    "G(R0eV5H4z5c`U?j~*QEVFwJ1agQc`Q+Jq*z;@N~)7=iY?r<0{U{D~&V(<CkBlV08>a6)1UI)qkat8TccycB8cRi_huEjaFJsoPR"
    "{nZe~D(Oaz@;hEQq9PA1#Xnb@TRB_o%X3{4=TuYTB+1hik*R20R91eF?yu%+f3bH-h>23_BLtzRl@z|-X=`uC6e(_gV|byyeHlLE"
    "G`Wl|L03M<D?r3iUn6IU?%&Nf^Uc0t==G+{Dor!}z3Kjz_<q+Op_$0hHa%IeOW!}Gn$M15OY&8dwt0xUkA(o#QO7d=&Ctf|uFEC8"
    "Z4Bex73&6InU=K6_j<Fp4b_M(-8T1Aeh^<;uHPtS6?qG|tb1g)*IU$<D9R!yx<zR4GYjz=(GibPx&8{WUPXg%o!af+&LQV+(I`dt"
    "m{v!H-3PmgWZqEI-OI%Vg(*tCI^!(w?n_1wpqmbvvYYn<sFbZYw<(L`mFHI@GDF1a9@0(pN~^p(Eql}~^2Lr;;$v+X`s{GBLHp&l"
    "O5n+@jtojYPeLsRPF9BC`Ge0moCZZU=iOVP2!ytOs}A-Rf#IAks56I^N(mPCW?honqGdwi=`fnJhLiPTDI>OBhhxSM(OFQ$sV!(L"
    "5;jv8-;JH!K8lltu;|d3xPCoCitJ7C!}d3Qe9UEed&(LyVxAc4-jCNcwavN$H2cYQMu^K6Fb#hKP0#>E)Ig<Cguup0kUMP?6{uZw"
    "=$BL;{o-`)fs`q2^E`llrCV4(V}(K@O-()=juX=V8r{PnqZ&J$!d6rgr}GQ#+qPddAr^9INGsoA-oNIypM2?S%}wfTNP>aLV58s^"
    "gQKA5LRt@AUOPZdPjH$a92qF=X8xxS_k%0YcTXDjryVHfXAk?+7a04w2IX<B-Ui3raRYgTqIZD0uAb`B?vHm*@&t<A$6TL%kUtt%"
    "e;K+h`_NS=A*-f7>)2Ult@z%Wv|IY<iJi!DKI`;JYD}^FBY_{T>*d$Rek=@6tcK``-!`sJ`zqw^!0ZUyybVc<oE!FX)U?B&2lzzp"
    "r$CkucoVTYvbsE1@j?IbuCE%=rTRqru#g%?+Fl3zg4EYi^cG;w=F&Xu?dp0S&D$q6e{ku0U~HH5o3rDtKpsDG+<x46WCO+{d+2yL"
    "cNc6`bmAQ|GL{dcWZ)VNT!;wn6Vi4;(x6*r^R2jv<pA%XxpBSgqE9yb?8=56mp0PwThi6$_GZwx>c0IfJC$GrFA(9uYhgnI^Gw<I"
    "P7V{gLpSXP-qMRB+`h^e!uh9qc@ejFt*_MbcNH3$dxyCW9&daII;P)rZ`2;Jp$&(Bv$2!5Kiqb7qqVIr2uKZb)rGGPc*{<+xQJLB"
    "GN9<47sCX}A&R(XCQBxTdrA;E-K&6(q*!%d0_@ML1h<2Ykp7nmxr5Sbl^her&k5?diMiZ(+13>_{4f@vueF_Ru8ar8?BEvIx;36&"
    "$kvdg<R@efC}QrWM~nCf!!62_)w)-47QmQWtoJJ9S?f;o;L>zid2m5O=0nO_cdGl!w(bM_XzpU0sz!BncF<Mvrr5yy;!VMXJK(J{"
    "7Dk5@OS_=nz9cN~-|8{}4ni@a^gZFE%jVZd-VN`*c|YX7c~ff8rE^eGd8=tx1;L%K2i`w#J12O+ZE{(sT`IBNp1*>D7o{6V1j7p2"
    "^YDRpvlEMkCuIb`51Ntg-SnYX(}#8+VV2XbrVltZYu}^(UbehLYzmaSD@Uyy4spBu(#{rw_pL@i?^$#B(t`F2xP?;gS|iea*;bk#"
    "+(_MXr(;vsVt66luiT31Sbv+xjb$m!0%?&WYWR!w%Fp3NeY!Uw1YXY%-O``5H2}Wuy*{1=B1Xw($emKh)_uM5GjJ!vJps^d@Gf(E"
    "g{u~lsR^tT6Ml{sCMZJ~6V_K?qR-?xWJ~q?#Nhdy7&He#VO4MU?lg4w<!rvbSu9s)f{{cBV2W)tDH#V|PY)CmXjKwe3U1BbWax$>"
    ";?!%11s_a+jl#J{b^hR6pfOwH=g6I(ocV3Zp~;h<_x|ks)*II!!*9JY{W1Kug^4Zm+eE{~|0*_G{lJ6wIRDJPH~)M*BODLogX5=U"
    "gDy|AEi`r4f7@yPw$pqfJI!sM!}XYIZq=^xg+Bnj-noYvR`woc{V<Lq<Hf7DEM%15#Zm@ZeA0Mn`k6dgFFM96#pLrt6ZY+UnQxMT"
    "h~QR2cnpS<aJ-~6`C`sF1*WV_ggh(B@qb7&(=HM{aF<;H#rLuYy^2NhHg3f{+<q2#sNc=6Ru_v^Ffss<M{VRCp85{90)``2_&@z^"
    "YL~D)V+UfN$M{}Lr7h;=ay7JxU9Eadb582ZHO+-@^YzAqCzTdUrEm4x(tK!Sg%uIwChw~NZ<>F?+SW|*LN?M%bj>K}n>JgE#L$?F"
    "i6qAUV7*=i;~BMWQBGT+O_*luQ;_sotva>uulU_D%iAHF)>(kq8`8nQ?_1n_v6-2c(`@c*S;bk&;fOX)h*eX}(Y^<2YuSeP6<o^="
    "ub2V{*JAp8T3l-;@Ys=Ct3V|lP+4GZC+Tn|kzo^`_Uh%u{JL(O&;^p)g`6-bO(8oufPv8Lz?U}hvgXbH>f+w_;{G_S8Hjf4?P_w*"
    "d5obpjf~Y=&DUbJN_>$EVdEg#?v~7?*4M^bV69x%U9<h*Drl__#}q#dX{K!Uy~SeI|IE)A19Q?cf{K0&008XH%l%GHcf%+oCQ0b~"
    "CjEPz&%43yO>|rqR*CKQUNlp=<;fuy-zs46W=(ZCsaC07<Be{&S4!eQ&6nR6&P-Ow@e^rU&u<rkcPUXy2_yC9i{g~)#qtV^;BWDB"
    "=ha`43$;=N)0zJgRo~yplw5#dJ0Jf3U|++1yIL;95ZArsUhK%LmFK3sQbq;yvn<c$p^|thGQ8wP&NKPKc%E_nl2b}K)-Pl8iC&n_"
    "!*cVYKQZ%(QA$B61*McarJza+(+nz=Q>mOv<)&2ALi)tbCjv;#$T{U1Q8P@b5xrEDxuTRYWi}0)m>0^E74$Nq%;wWXr%<K2lzH(o"
    "rcVZ$xlW;Gu*&qp<SFT;(s{-PKe`!3gRv34P&4!h3apg$GS)A;Vd7<^Uo`5(3uR`MxuDDiWiBamNtsK^%qcUc%p=M?qRb=8T<OeQ"
    "Pl;kgFB3i7#e`BSN*Uv&n3O=27;U78my%MrP60sC8D?HoPt^;hC>)BsW@4Msp|KE6rS6QWJ7en3n7T8exxr}MOM2ln+%$g}O)W-K"
    "tDrewm^oh(TBsQ#J>24jQfMqjCNrlLPAN15C6y`(PMK2*;kl%lP?qM!e9|v`WL|V0PIYmrol_}Ja5&Y@sdjDvQl*^Q!)ds=ULZw9"
    "EgTc%F~J!#lVb9iPiEQ}x`BbqiTdSCzm&Oo(Y2RE{Ys*KB@wHVh*e3%YGhG1uBT{8bG4b7W`<KKUDpV7tWXW27phCa5tN(O>4=&-"
    "%1v=oO0{RA{&QHw4fxA%PVt*l{N@zDAg9nv9)v>mLcZjhbm&znmbre=YS+t5F8j<`|Kf#F3iBv}p`Jyq`=ozmIlY*af?i5`p`v<e"
    "h?k09#`H4LFEpBYPLOF%<~c#m2{N&doTh7@6XcvA=LDH%G7Vxu!y#S>GEH)#JmQ5QGlER>KW7A)7*kHz$qjxAf?N<};#ssX#S1|$"
    "2(n(P#ZxWRBJ<^dk+;r9xe-Q)A$xqeS$EFz6Rj`J3!$SVbd-b+A`nEi#S5XMBy<q%XhaI$rZ1UCXm|sVhKEYgViPaSqe?lahH+{b"
    "aqgT5R?aJrgf&u2-jZxsOZqYL5J5H+koS{9ExFmmO+PYjQ#6a}vAjv47e)lpKq)Atpp-I9GzFOeKskl!rOY+aBw40KRttJ5>4nov"
    "LxTy50hj0I6BW;WI$i3QvZ+)zqomrkWG6-}w@JFpVLmij4cX`V6SW4jtRP{dAmK-hGSd(BK~|?<v{Y0QN=ijT>4hu4q8i0983lVr"
    "$JF@I_gtqi{h}p#^@;K@he?T-u`WKMJR{H?A*^691UQhak)Q-BPgUx%twtlDwHh;Yc9QdkfFBkbA+Kq<9MW<*G<j&b9MU>I9RJ?e"
    "Jl(!#o7)+qp;{>?Z{`-gvxT^+|9v!HUfq4!d8HIow58b9imE@QlQZ%EsSR#3zy9KQuZzQE7EC2xDA7WR6^ak4ZYohii4lq=D)9lL"
    "k1V0MqY@XCsE{{3!+Ca6-4RIQkE~k>8cN83fC1K`XteyJ21j95EeEv})H0YT!l{;#{G%3BsfdXDBQq;btGKEX0~8Zg3{){s#rf3K"
    "Q4CWtOU3&Xy8}s41Vv_6b41N)F29a)wdmy^`BgC+wFXA=YbC!bc2gCKCdfaED9Ep4`E@M6j^$S+<f@Itcw!+}-ks5RVJP^-Iz=Vw"
    "lssG9uC_isOifLAgz1euAnDe;DwIq7Nh}#4^NZD0xSX1TPFYh%o|Y`Sw7u=JvR*2$%qN_3xAmP=!wa1J-|^Ag_xsb64}aw^_}@EJ"
    "LSAB1+J9-!mZE14)GDu|9Y|$)N=c`b8$UU*q;buaHvST2kE9V)bKBW>?;uUuh25j~gqeRczpKT}*v$K}G<K@AV{L_tHof#n*I=sE"
    "5G;=xDS8tpD-z163N;z-&V%iCs-U9F)#d&5Dt)cGxKdVehxMnm7?<eCHegIK$2c%yFg-`Y;R)nTS8h#Gf^)mtEO2!AS%oi*K-%K$"
    "*JfPNRae@Keky+KN&}KVcW3)}D8|1##jojs%AoSiWNkB9+f24^CIQW4`)0CzM{lICa3r(8mewXxhIsq`<eP+a@>Yrw^3PlO;f;iM"
    "B7M)FoyZSU*@V+Q)r8X%JP`8c^sWA-+9kdnAW=Q0Q<bJOPIWP4#N(}gAP2sn5~R~Zrp;vY&d%kVgnM{|zp}mO?`3;sQ%_{#k!-H|"
    "e0rpS$v-m7=?pc^P}S_n85JjtQR2kiNNbfOp)L2y-Mn3W!%60Jd2xNeNu3is%NzEnO|gTGl}LEk<W$GC&XIF+v%?HaLu}5VotqoM"
    "Cdq+#?Ez?P0tSc&LR3<u#|35EAvnOU(|SgbU8u$~?rliT-vgRJ-PNB2-rsf|6j;n6BW9t<ywX!n6luvkfa#DrfSlA9t0<{%fpW{f"
    "nXmmFh9R2VP`^NXQiS(xumqnC7UQ!{SzeY<$|ycIqJ2h;xC5nD{IJNp7Uc6~ZWWtf$W?THw@?v&>s0#Vh4Bdw1WVbsMRr@6E4&OE"
    "tL_nc;NY}|#6d-$eMp>%d#t;N!BsrsMr@zjWUiZrM&McZI0oz%oB%ijq<&e>b%8KoqB#W<HXUy1gKzQNO3n%79$>lC#t}@A0Z1ZT"
    "8ZF82JP*OOeIs`ux~-xQ=+2=OdZb_zgV{HK+{Tzou!%$7ID_vMO!7=EF7aS^6nK<)a6CqMRCtW>z_P=_!#SFG019YS1}cT~vpfT("
    "%0R0!P^&Bl6b2{^P#B;vKw*HQs925@wH)VZIZo4ZoTcRq-x$8($S`O04U7$4Vdx6Zi^M}ULZ1yXO={5<hORJl1?u)3r%K`hDCkOo"
    "+6&ZPp!Nc_7yA4WwHK(p$aFb<NJ%G?`lJ#MKtb(LMvDiap!P!74n*Q8UpxQ>h%A7}5)CZTz%tW`B_14)5grvDV>}dS96pE#py-{m"
    "=0<2B^vvP`C}?1b29{_b6wl%TC}?1*8;FsH0$Mx(g#ii!6b2{-pcH^o07?NU1)vmwQUFQ;D2k`$9GKw11P3NKFoEM2@fhJz;i1c^"
    "+D9lpLh%ubk5C+kHsUeDqrzj12Z{rcBOr1FM2>*S5fF*v#k@jA6)LJwQH6@2C>Ia#e^gYVq6!t^2vR%%1r=4Os6s`Ru1HG}7_kZ?"
    "R$;^{j97&ct1w~}My$e!RT!}fBUWL=DvVf#5vwp_6-KPWh*cP|3L{ow#43zfg%PVTVpRbsu>7e?Kq&#G1e6j`N<b+Ar391`P?Ug@"
    "kAc=P&^iWM$3QDihr|P#AfR;&w2pyRoaBlJplD$kXdMHsIED}pK+)nE&^iWMabzJLfC99Rfz~n5iUSYv02H8g4784cRveCq2cQ70"
    "W1w{mwBocxJOBk~9RsanpcUsR`2={G0522ZWdgjwo<uxGcvN^m<OE(|dm<iy0=!IsmkIC!GcWM~6yRk7TLds721dldh!_|V%d}Aj"
    "EF{2)7#I-)BVuH(K?WUw0-FdhB1VQ>s7RY+XoC!Gj-d~Uv?+!*#L#9K+6Y4*A87*&ZGNGRFSO|e9V}_<4{iIQEkCref<BGXHXqvJ"
    "L)$NCYmc0aOY}(=9tsMW4Fj`bU^WcQMjt6NFdGJD!@z79n2kQWWZ(!49D#u&FmMEY9?ifJ7&rn0M_}Lx`Z$__BQS6T29ChM5$IeV"
    "9D#u&FmMD0j-bz}88`w1M_{GiY3jWu+6j8iK(86-HKPN5v=j82fnGDvYi8`600r&jXeUQIjR}B)0s_xK;28)!1A*74@(cu?fxt5m"
    "cm@K`K;Rh&JOhDeAn*(Xo`JG6P<95&&Oq6jJ^}@0XQ1p1l%0XHGi_V~%FaO987MoebPebcC_4jXXQ1p11dxFMG7vxp0?0rB83-T)"
    "0c0S63<QvAQx*_F1_H=H02v4%)90`tfD8nXjdkr9cYS6H0?0rB8AuQV31T2Y3?ztYlQxhb1`@<Tf*43p0UA<(h7_P71!zbC8d89U"
    "6rdpmXh@Oi;yGDz-~lK(pyYr8%LWLu1%%lG!fXLyR-1_x5M~Pqvjv3N0>Z2|AQKNjVSs|OgiLSEu{qDMJ<qT~&#*<$pis%6QpvDo"
    "&#-CFux-x@K!IsSRsu>1C?%kjfKmcV2`D9?lz>tKinefpnMlR~g#!u)6b>jHP&lA)K;eKg0+bP;i~wZ>C?h}_0m=waMu0K`lo6m*"
    "fKmZU1t=AuRDe<eN(Cqtpj3cT0m>Lq#(**glrf-;0c8v*V?Y@L${0|_fHDD;37|{>WdbM@K$!r_1W+b`GQp`)2K@^rE%=c(5Y*;@"
    "1(_6K(t;mpvp{VWs7(U3L7+AV)W(3?6i^!iYBNA>1gK2_wE>_u|I@~Q+VoEw{%Ny6ZS<#2{<OiLHuuxUe%jPe8~SN8KW*fvP5iWh"
    "pEmE)#(mnfPaF1W3ps5cr>*0(ZJf4@({^#%Do)$PX^S{**{1E<v{jq7Y14*m+Kf#bv1t=FZNMfTfPzU2OK9-`6inJ2lQzesg=w^S"
    "C?yw25C;k3AVC}?h=T-ikRT2c#6f~MNDv1J;vhjBB#46qagZPm62w7*I7ko&3F06@93+T?1aXic4idycf;dPJ2MOXJK^!EAg9LGq"
    "APy45L4r6)5C;k3AVC}?h=T-ikRT2c#6f~MNDv1J;vhjBB#46qagZPm62w7*c&3$#P%DB2agZPm62w7*I7ko&3F06@93+T?1aXic"
    "4idycf*K2iRv=BKLD3iX<ENU9FD)xSOVeMD0;ih_Uh<h%Nbl8@evm58KT(k&kLu+`oqUB)mT-eE4phIH;~RPLK3Mkc@w@5S@#*f{"
    "gLh}g;j;g@*Y+J@2>&?WJ(}+C?jM9phYKCNdp|w?cyxSr@bS(0RGso7Y4_d1{~pU@&f}x$-pBm|(Z1Q)>F(L|{qe`s1JTlV&DYu4"
    "?%Db5<H_mq+40`-k@+w^+uhqemg##3`%~4kne~mz?Vby8(|^jm;_Lf^)9K-KZ};QD(ZQSP>#6S3i=DmQcY6m%yQ-b?=keR~cOsvx"
    ";q}4015swWdpeaMP7n6ZPiMy;-y9v!cKufRAJN_Y<GpjB{>6^zhs=BMdfJ(85M`(Nb-3u;eJ2KLcJOiU_}y9i>&fn$U8>Rja=b4J"
    "i0a>{{?Ddo=Y(E^_S1ve$?;60w!y#DYBw16p@fFOfQ}3SIw{9N_H_DMcVE1Gv_{2lj*k!<Sq<vVyuH8awj+z3#M(w6=ZBFq(t$>Q"
    "k23Y+0UMgYdD5hzmiJ4w#NW;@Tb4ei2Zdu3rHC=8F~~9KF$gj!GDtE`mlR(HTLxDKQwC24O9n><Lk2$vI|erfGX^gPD+VV9BL*J^"
    "8wM8!69x|k3kC-U0|x&E`vvy}^9An(>jmcp;|1RZ+XdGJ(*@53%LT^;!v((uy9KuevjwjOs|BY8qXnM@n+2Bzla)Ny8>6%N&FyM$"
    "adEwR&}qE(uM#$j`XkH!P~tS+a<A0K&f9*)9~u9{Iu1q|#|=x!yy!ViB-8Xoy+7ZTKJEvbidZ0aFK-r0>G-D22%p>(IqgXMafS%g"
    ")u5}^fk)7~dyO%-irzgOXO3~G<-+8F?P;6#!dmK~hwa9^Mjpl<U)<l;7Xd@{l;+veR+15{bDF(1w4~0$#s>T1x>gI~UA>WE?*cZO"
    "V%0c{%vp3Y!LmuNU;bzJ<v+8RlMny1(>A`|o9>I|B?B+JVH<~!+Fw=7PFj}uD}Pb_?Uc%STCtqF<yh8Ju4$$y%`#J3#gRKXOsZ8>"
    "TbhDb>-$^RqfBSv!W1-~d;3c|jn11!BUl`@Sp1snL4&2>;@ez~+n8rBvt0bM``XjRrhhU9UJp8~F5TSD?+|{jvrPFnp3Lcr)d?&0"
    "PwmG@emN6}vcAGgU-6Qu@AxIFL)Z}M{ClHCvCm=^-3j7h64{Omr0fAwrU2nRKzIs}ss~7w0%Y6+WSjzI(gS3Y)}3;Acgj|G%HiGd"
    "fhcc|E|fs)UwEJeN%X+59<(URo`BqPIC9H&TgnHt#en&u*Vdi0u5{c3k^X75x}Mj|=2PPkRD4}5@8(xBx~N~P=__R~I<psk_Odg3"
    ">1XGi*}0#6+?jpsXV1I)nw!qrjvJ%0*vRFYiVBWA-Zy~3yUZ`WAae>9=>-d?U^zrwunY3^g4`)MN-sEa<&gA(l~Zt>UU2M=;{ai*"
    "p)x3%4-)d6q620@?oNYzz;NcJC$9}C$~}>7z_fMIR17Fuctr=Gsc_L$4iS>wT1Nwlj@+WvfTEQ*o3cSO(JRb{6y|PWKBQ)zwVFMw"
    "-A(buW^-8IU*CmyZ2QWguMjQQi`8_gVw6d*iKp`$DZJjzt+XTQG}rq5Ua4txf^>TLXTAAieV<)?ncvh_f^_ydUCQfc(j%vG<|@@Y"
    "Vu$zli=8X!w2<6_o=s<pZv_3mlVj<fpp$9x9qPLJY@GYnYsVRI!0WFQU4>F*Ion-(z`rOtY1DolwWmhw&GKq$#ov)$nJMDK-+wC&"
    "S}wI=0v#9XkM=pbXZpR3@CD>DxYtMh>HPD2t+p|j^_G0v%bkql{xs-lyT|i=Pk25=e`vcyZsBg(glu)(CU^M?S2vC=47S>y5;q}v"
    "(ELF0eL)+(-oalj+#@KLqK^3KL@)AkhQ0NwT*oKs0-*G#YB_&Jst*x|kL}!)?&m+PFGJaNvY)#Z?!)(h9t#T+idqy2om90$c+6H3"
    "N=JUZh$9a6QzB#9oyWkw`hKA%zC%38<cONx>;8RLD9tt|XS@4nU5HF1S&^pa+iUuh4@4U`o~6T&z)=3YG32?o?haz%vNhwg+DI(<"
    "BcrRPNAS@dX@iRl^D~Zgr@JD%S<8dw3n7$j?r)+qR`T5taZCwZ6l3{*Tz7wBx8e}_F7125AOx;<yTZaXg=5@2yC6iV6G$RW@nU%u"
    "uOqyQm*<NSt}Qr+i<`q}6f{}F&d`EjjZEWS-W#r$t?_DtEOial<@`>p_4%eNUeuQ3Cf&9?{C7toA~!Y*8D!ItPUGCB74pr*eeVqU"
    "_Vw<PLi)PF-lTfB6>6vn1>YY>j>52a=A<Qp@#~0UPd@tNpseUTfe=kjEG2uMxVU-~j{O?PLt+6!Mq+k*l855Zc6Y)jducrxQi{4W"
    "q)dz0hC3Eyj;{g{#njoOCYkSo1ksNmdi&X7!uo8`4HSC&uT~y;*l2TSuW|3hF2iMN&!ef$9>~w;?3G%bvOVg>gby7q)i~aZM@$X5"
    ">5Dt?YcspOFn~zRbs2Fr5dRgSR{fx>=r{bs#bQjVnX7%sbyA<p`Q}2pf(k|Q)m14m5JFJfF@aNSitLgs2&JesIv7SD*%&}AQi()&"
    "@NFraZ}xSEo|#bPn&$*8cAh0CA<aiKOZQecx7Tyo<XRxG<?hH0KRn;KBg?&Z)YsC5LuZ!Fy+FOJLeQ%9?P^VH+_G)3vj+k^7T%8a"
    "-z1-_H-8nz`v>h+V88f?8tuitJ%zAKLmnH)R#RKWKwMU0t59#?IxZABG7?Gd)x(2`Iq-I+-^q<)Wwq8hc6`rY6j>0Ay*OJi!pk(A"
    "h2k+Q#if%4U!)0wr$x~ll5nW8Fd=i)6y7LqOY@w}NJ6o(Vv{g$%jSO8ppPDZ#?3-Vi>aw1d1G5YQuT(WujgRRox-t66CT5%<B@jI"
    "l8VvroE9@_vAT=~wuD(;vr<A0uubJ!wsRhSKlCl@?~6M#ku9xE%1RJ4<wJ1hcrMV~0JzFcn(ZYm<~_{|IV?5}ZmGs*B`A1?Gpie&"
    ";kF(xFIJ7ER9gaV0c@#kT-)27usyCQP@3~q+hK9rg|QQU*LWJ<iF+Ql3n&N5jVombM@^glTx@RZJL<Q0R_|y#g*1FRzn*`S-d#7r"
    "oQ800<eUs`l#CDGoi1nA?R9Ns+le@{4$py4d+Wdk#1;sfEbVa9=+1g|RT~eJm-QyPKlxUFn_oxP*usq$+^^pHdbhvY5TY$hQag`("
    "Zz*t<$?2_sB_n)M!<lnyQt<_&hie3dBELRXm`hOPKlMT1H@&>vrnJ`l6CA%j-64b*8P{bE;iC{pqnmg0D;37w<q-JTd<%%LQpIRf"
    "hb#GEOS1%~9T!@YHehE<g%WnSiTefDk9EMcb(@<7Pj|{rU4>=B+AFd~@+v>wrcq&eM~9KM07k5sR6kmZ%(k{!*Zr^i4d$wxEg`u="
    "SrX)}c(%J2q^%3jQ3vkv$!u9u5m`ytQsG0O9{04v$BB*^ZH271qDaeR9P4=<Xi80mFt`a6m8U1Fs3V8JYzvCDiDeyOGK!&{No!{0"
    "OVcr_0u72o+1qP3rXYOc6+C3~K5(J`Uco<N1wVWto;F!6<-^C0&v`U9yj+4EK<v-YdxeGrlD~TFJ~CA(dpeONQ5t)4o0`u8OLM6U"
    "xYRdoE*?hyoc+K#gmwcqe9q=t;cSEQc2QiXQZIJEqvn!wU~NN;taCqK{{ct$nNGJhBOny`4d}9kFdmj&f6K$s{*XhM)SkU;X=?n@"
    "eY9LYbTX`=@6~2$k(qEU##OiSa`pHraNB_>Qk}MAX2fD?gt(YGlA{*ao>onv=qH{_k3x~!4F*((5@Wxjt?+}aBV)!=HaoobO>_j@"
    "MpkeSh?^tN_THTim^(J^0sE|tZs4V_GPX0BJZ;-{NB2ecR;wMm!5ilyePpR5^dV$&W80a9g(;)52q-XUs^ad%cbu;eo=*Cl@}s5i"
    ">ALvQJGpXia%o_X9;53w7PQWh3C&5PqV1ZLO{Q3ThuR_ffzN``(CkKky}N9*$(?2Z3g>o<eKoZUl`Pj&pqjkhW<1YgDSGT9v=(FP"
    "h@Y5wJbR1wUzrurZvSUtNOl0lzye4!i<1ZC`T$yNMejO<KS#mVs5^QVm5Ry}&#6xuV#w3h%6^xRbObYZ%V1@I{?9f~SqDCN(z{(&"
    "o5rl2Bu{pI-^};0&7?iZn{I<X981b|SEuAWtN&eZcCYWR?&ph?{BH%p5TMiYDvfq>qxJ2|zHDy<DcLB{f|?|?Ltz#X=eiZt&QOG}"
    "%sps0ej~X-@)yB7?&h0$V-FG1FgnH(o>7RS2vf)YQX-|8z>!eFb`w<6!Poo6?Yv!ea|Oh`5aO!uT?6W{;$hpS>Ykc_%*Nvf8Dtdx"
    "tW3l$<cC*SYyh&~1F)R|kk?)1l2v|C11gg{=_EC1vf&zz>_j}P+LcM=TkO_o%Z#w^TG>{O^o<jPCR@jOi_X-sla)$4<+CF)8C3=l"
    "Yfsd?!i`2(kp(0=GM~!Vh?d;|oCBwz_Erv!+AROP<MY$FZtzfVOQx?n4pqC(QjL|Gb;%>>PhoX?Gmj`oU4v-CP>;q!l08RZ5xD~;"
    ">UG1?I#nOb(BbwZ_S=$X#GTmYulJ&@fm;VGa4i42UU%)>)%rhQF76uhtB6j;rWB!Uo=&?}N+BU!5D0F?ve)xM{(k(mTWvH;;FMm<"
    "t<k-)vHm6(q1gj(y7tEkjw{HC*1TUVFYd1m-?f_MpbK!xpgJ<OQ;e>a-od+I<fmELKh;a$a@f}BTv?`$+Qpo+>0PVa6nkIf00gGj"
    "2d`h<_xlmZwQr04m?O=BY>=8y!q(KWSZ(dFJFdnkaVvO7bBH)+nB3K32{#%oOsa1Qiam8pEtIcdUf-LkZYfA#J$wlcRVFuN&Q}qK"
    "uUR$uedTXB{}7FGubw!2gc7_tKz=_}(J5@{IP<5>>HKq$VU2v9tYO`U_e<ql+;@akWC0%v+p}(UG?VVFy6<E*?(s?g3?R_X2>k`-"
    "&(ysP`;JC%Mf(~|qtFh?JF)EE)r{~N;j72Fp-_P0S7D6j4r2K&uN!d7v5bBny5jq7__NUHCOWBD)H;qsE3kuOX+FOYeXbi}55wI`"
    "O&6l_G$Cr3uwqsJxfUz^bbfiS6h~rp37Bp(3QyMRQuBXD0<Uygr-Jy^s}7~dexnGplwS>|2mpm-u&pUGud>7Xg02jyH}}j?uEmx_"
    "?PfWj^|OfvOjoYMb-n!R-@W#8);7nn4zsdUe=?l|4!Jc*il3Y`Y@MPGB?p7<3$1%sSN??LAemV_6M3R*(oJ<(zh8-MMW<dw?tC&v"
    "^kb)~eGm~>hEN9o=tArE?32yl1p0Hel<r6_7vFx*qhE6#-8M%Bi>PnBK96V5_JAwm7b$;+ev#ToE=KnrU!Sx3@;8P5MOWq=2c2?+"
    "gQuTS>TPLRUOm>vaFF1ZtV3!V4gKLhoIXCnh^WD7q9?p7@8(&TRn^AxikNIU=9sqjy4?%yqsU}`6KLv1`!>v*$a&z)07U!RS>Wui"
    "ed?zUtjOwV_#FtiRe#fW*ctXc-r<%UPO}^j=Z&?obG{b-*7A?u<Zw^(A|E@-+b4&?Pk{qIe^GQAdq3IA*mOJNeK}-a2j}xn$fVt8"
    "cqXvGBTWpi`rQk^>};bkHq0Uoq{s)49j&OJsn!j^$9tL@e25;*hFR(%H#~`h)4Vgh#FJhB+LjqXTK9W<{`e{WtS8P;v^f{weY9Cb"
    "G-iIXea~yHMx?m2e<D9|*Uo)Z-y@nrY;)LZSy4GA&;8E-VtlF7@aKE=-@Et|MFL&v2^cLs4jr~p_J9aEwrzLc`su#Vudn?36yzC3"
    ")M;VB^?%%I#*cO&;mP1%@02j$AlTZ^_zrPf{xPCaL3(Z_Y||aC?YX1d#YG@X3-7io+cbPPesBE)SJzH)AwAV>&-Fh-A#^OD!^KVH"
    "o~zszH$(n&ovzUkX%t0=NNo+m?m&EHgfp5A>e~y)+c>IrH`}xBC{BZ2l{B=N$YA(VPP(hx+i*0qn7|rog(c2yzacTs<F#e+iF`<?"
    "_4J6Qw1IWGa0oPGb#uRrS#u3;h6M~eYx@?m^)=WWIM+F_ebvN58pKsQUW;64QOAU#h8Q#678MpHtOnSw>)H+Q@0kU>Wkm}4-Y<Sj"
    "E>X#a)K2M`pb|Y!l2eT2z0-{(X|>Z++^c8fsGoS%0MV`8zKHKH6{+*V9{fC+#kY-*dD446s7(rf)GY-KGe;UAFQp9oL&cMn83Gei"
    "HPC}#hejnfGun>ep5L;2j1=GPanB0(<#^readY>4P}FQhdoSN_IUw2dGSy4E|MI})udVlfGzr)q0dUXkiO1WKJs%+fhXaqcE|1yY"
    "!lh@panmkpK7`AO;aW?l<iTp4kDc{8J`rNIdnjxqqDLUm1g2QUG|vIuV5<d|PBEwy4K*JZ4eREn6@1x;$;lkH`>TCrz`t0<7rDBt"
    "Zh({7ikq0XE<kM>4Z1_!UNz21ZtP5uzGbBK56uN0?E-&a``i!Q1r{s%NbC>&7)*9rPu#9Nv}C(=0pF7RVWbAkibcU17+8yZq{_X~"
    "{_5ghyIe>=Mt_K(yne=+J<3&|=|~4VmRHT@|EYVN3aX29cMd?hPUoaL7puOW&OguBit7fMuFc{sz^*qTKi-4e0xxN3G;(aT|C`3U"
    "Irk)^{7|kG<V6f7+INM>Ev-eARmm+zjkZiAuc<*xeZJ<k)2Gmm=x_#GvsMHX+vaO?D<+LTKGUvTt~*qv@`AP<AjC0IazAeMQgqs_"
    "yGL9v9CBUo$6MfsE@K}*XqIcEq8~EP`vMLoMJ06gR8k`{aLEMYA^|O8In=lDvmsg1ve=45SaN9o{S8F~(yxvU@#Q^f<>=k%++8iG"
    ">_$(1>!-(5ytWf#@se$Nb6qc2XY#}R{w@?8DHO}A6)VVf{VP8^D=!#dC@_uhOpK?^uH08FR_nOnda+pFudf^>LD|+xxw+b&)YtQR"
    "x?am*RF^%Fbhd!ET5pr9O|{{*rpt|k%&{v(_Uo=(m(s~{Bxm9Im~tKFbYy)PSByl-{8`9F+XQoaG(*FV(~8D6G=WrDIi@%D6&<Vw"
    "l0y#NzxyKk>Jgm|NdIVO?OR9n&29H&7K1)lxjJ=WB9mnXAI`Lt4hg&Kx)bv5Hz5IZANN0CeJz8g&dFCx?!-R+^J*E(o#(FTcT+E}"
    "BUwj&E5llsR$Hxn`>TysuWZuPKArK(-Oz*5Uu5G2V$)?JQ(vrZR+qL;?9$?iyXLD?Xs8B0rVZOFerz8KGLW4gkJr7*ygvv_E-q3q"
    "73g?)!=wnZt&aq6un-X@^h3FWoIanPBsv{VNZS$Q+R0B5OwQ~H^%mQ4QxZB(&f1QSnlc+~xH??}+chX1oO5q8;5KX<W1i{*`ssoY"
    "K4_SK%Ot;LlAlN>*|HO$kjKIANemveWS@?L{MKju)@S_IXZ$FA##7QZlE=3}+~nLnxT|k#x0sAxE>m4-+mMQ%hS&uK(g<Av$+Nb0"
    "J!X&>%lRg}6%1OGY+pd{_G|0Q<^eI=1*bFkqI*o}Zr2dhCA0$92i*V0+yaM7bvp;P*G9w!I<i0>6v^pZhc{HUhQ7H6r}W!jGPZR}"
    "*tQ8%;b3_&7v#`7jz#*c_T3JskTSMC427BT>|op*TpfnvcU!{S(?)3jg%BQ&{ip-_IR^h>Bi@dY>>cX13$!quv6q{44Re2eSMN3v"
    "kV0-OKh4+D)$V~h)NS0#d=d$*1I(Mb4a^wrdC9i0UEg2Mk1y_T>kG?iO*_>SG2B{Wi+N9Xu)#u;67@mYbx&`LzUNwDRKmu4{^X-E"
    "quVf%0~4#~t;n~(SiHxE<!e7XOZ#52(M7c+19HQBFbjzSG0O?N4i~Jg^lrCuSeO<YAMR9-t=sf70vb%wRAtyy?=P+vGI9;9n`VnE"
    "*gLtj;&Of?YL#6Tv{VPVQtrGvCgHwaMsIHHq>fWO%l2nW(qC+#KLiwSvRmz#vw^$3&g{~+QncH0QgTN8+cz=aIsyj02pasQmLO}s"
    ")cmldk7SO{g~n6-lS~AAh&yJ&fZI?>6Tvv4_k-e@^pn+kzrL%xTV;9HZ+q--^_6ChUEx~r7~5)hW9fU4-$QOdSFpOP7n|4X`~FtT"
    "tW7vVleuf^+-aXYdU7V0q1l;U2~6!fv-`_={%Iloh{MLW-T6Qsnw>BQ-h{SIz~|B8>;2*~4Ws+0BfYDw7I&4nMoZE#6Snd~m%N!2"
    "?-0$VqyjFvQw0Z+yVMdip;Gg!>C~0Edol%Snwd4WCnk5kBqNz-jbBmf+__9I=io1;z7Jj$@<GN4QW|}@|FxtrQ?rwoa4v{D0Jks2"
    "M7lEu+s#FOIK`4wv~?3@VG@ubQd+r|m4Ydqw|}7o<!^Rzc~6p6tEeNRdy;)Sw{zR1Ns#JulilAe#M%<))c(Er5MNdZmijLTXI-H~"
    "wq(HV9>jM!CV6z!UvFYxuLK(UMG@@(Lis{h^V7V=E^q&JBx`pz9!}JlfYaEh#fzs7O&5scJFE~2mT6s^M?j}EDx?o;`=rOYC1M42"
    "X$$oI;f{>$J>i2xD5v<T4lwC~UPm0t)It2M0Qb$!*mj_~VcW%qdd8xo)N6S!prtJerF&W(caXGV$4LzO&*`58#z$~F@0YgAxjT3Z"
    "P6Hdx+Jc&@l5{j~et~wXBgI@?3lv|h;>U%Qr4|%wbFsKI7x%p6V=12aMs((A7at>`!WvkVFRcQjF4;f!sdjU`IF8LisDOJy?K%xE"
    "TNMvc-y|!f+wHYvj>j?UhQV4#Rw<0T_Y5*N!5(acox)s#++u5*pAI1~(q=V?eZ|^G4-WUR0|v&pM-#uPJ4{AkyXyGqZiicUIE)uC"
    "C=g?@_x$jYdd3EI)_e`GgJgd>gM2SMxsv<4p42<n;vCza4z<<(YKUT$bfZT39WNYFk%yMzpR3KSoGtd{xh{!wswr`j<mrmYR5UIs"
    "D?dp0SM#;M*t;aeL@D(Vg3!}S3SaNEwYOu66gR&yyini144-kDT*j85E1%;PAmXU6k+Vei@8+BNX5TRMdedc<rkVcUbbm{HziW@s"
    "Oyp>ro-Ej<@1Ii5XUDK5`Kn3VJVf2cLICQhV;TQuXk&KQ<&xeuhVkx-bpx<WOWNgoz1iD_YQ&aqoBJt0h%YVIZ<Ml%yaim=J+j;D"
    "Eow^?WswuzA~g7!g?NqVh{vd0e+5~uqQSRL?e=fykaM?al%jh~tE0m1gWW_jZ>Z_+<>G?E6s2CBah7-YC8Gz>O@~a`&HDjV%GR6P"
    "l*RGN^Q#e=A>woo=_Y!mRo<PJJ!%&DVn-|Su{I2Sb~xFf{c>9+@Z?rU2Bn@Sp_T(DD?{-7!Dk#!gCd*r?k!OSLfgMp2m6Y^a84K0"
    "nZrt@1dDsKE=g_CGNJHv7|mJ3$$GJr5!<fAG2@5mEGXjC7PJ)!o2iTM#?EdZ#mPcgbZAUmzaAk)_NMq@`<p&K=CZs!WsMjyPYiYM"
    "$LpHfW?ccA{p30$#AOSZhChKOXn-PWpwcKpVB;jnowkVz)Gj*oODd0kaXR-v%9OTw9zeg+Ev%ohLLrf+CLa#R3F&{0?qQHojU7&5"
    "D=LZ8`Gxjv+pn4s3pq5TmG3a`Uvt|}zVx-`CUrI>!9ZlNQE-aEQP6WCtp_i!9iXNsIL!}^3>0=V|I>&2!4>GcCk^}44ixjVhyCdb"
    "jQw1L^0-!SgX8YFfjmOdJ3w7mPjzYc$Gaza0>$oQuFpQmAC0TO4BeJ}=qi+uRa2jJ>@2fZd~Z$KEq(OFPGmWsb^0VVrr7<Fzz^5;"
    "@@r#17KSHQL-fRN8&{`&74mjqc7$!-hNMN#4SP9i+TqUwd?NQ#Aj=25iC7(3U7oA>p#ON+SB>aWeIk8WNDU)xuLFKT>T4-_3ovJM"
    "X&&}=bv=*f?UR~6xb!_Rw#)j>*>P7Oj~_X1KW;p-0ppQ9bUd893$`jc@s1f8%ZE`iaE%5oL<IK<X}ch4&@Hq1R@}sLfOpW`xZZWq"
    "CmVitWy6k38)^3~>1uO(Gw54&-+q>zN-%;Ki16UGupxnYrtEtshY8)Gn|1?l>BSLlU*!wo{8PQWh}*l?S8DmY3XROY!(0cCH$DU%"
    "({H*rY7f}ZhQq(v*h$+TZaccs+Ey0?qz1X_!dC~pWv5wOL@W*&Q1s4=VS?lkMcgx!C6mHEB?z4ERX|5lthz4&_UBcC+rdUi|I38j"
    "L20#0j)~&u1a;iRTyDH<>k1lv7z@zX+Ript#)D#Za0_hR8c#1|Ye-V^6EX)BF?Z9WMSO(e7Ujum-K#hYV9YJndlmAmb*Fi7X}YXD"
    "xF8|(A!V&Q)qQ1K_kn#hcd<=Xqq;gf=&E>AY~X$IreMMy@KzZMqeF_NT~Kdd5|;OGb(sJMp%_v6o^aA-^Xnt;hIik*A9CNkDK+TQ"
    "IjE?-)wHXE;Lg_r@1M7w6FlHHxvbMJmDq02U%|kO(v2g6VFm4Z_`ti_iABScGJ@X+%}Dod`p~QCL%WYK%V}5B2b`L<?@@m*Tiziy"
    "1<Ku(qgD=wxLtl}XA8mmRwJPItT}vXLHh;VLMeBx5oy0{E6opXr0%)Xv8ih@ypZl!ZpC!0zs=*uvJ_^4w8#-P{Kb0Z=kTIF-5U@B"
    "ujhwu=}+1k0AKfBAI}02qhvGWPN`$-zFzqmxRc?Y0O&S&m$|*dRSU_~1lEZOKSv7_lp%}>>nkwPXYw4frTTqh@O(}TnuDOQs<(T0"
    "8oK*(HecT?ma8+tNFoF<#WtFhj03Ny2Z{-_DhVtFw`OlLbVCtw>NUiI4<^7y;oPG-fAB5Pn62@1<jzmd{I=xK<jK!_e|CQBjq8u$"
    "x89ik7=GKr#FqJOqT%9y6&tO7;K6&Ge`epCe?FcOj)(EV@l&!vm#5hln!4-1?KFSeX+Dvi=C;q_dQ3I9YFGKfAAnx(+`|kjdyley"
    "7)O!u;?-LgGRp5_DFZD&X}mQ3OrES49pjZ^^7)|&`}V!eH_1Rma4R7^2E$1>UQ(KTG3T5DQ&uKIo|WYIKctyy7l|IY%dUXpd)b3t"
    "#Ugndw_+Y{KMOq6@8(yli^VD!8Gy*6Hu4TneFs|s!x1a|pZ+$rOIV(<1F_Fze6OX_7V~ns8rsCJRz0RUC-vo;=EAr6dgH;9N{gk^"
    "w|Z@9J~XnziimNO_f>#5%|BsnYo>T18|fvwW)$>Io2^A+Xw1b#5@Ua`Uax}jjM}y+r!CMXOtbYVNcyZ+o!a+T{O*|L?T}6DEI{lH"
    ">EPe@EpEQp%uLH^Hutrx;;iIwL>ni>sww7Z-vhO^Y{UBsuH}YTOo4-IG5tO*t~C>Q?8vQEpb`(LEHJl|bU2g9u!&E5_3~nVT{lkX"
    "0?F+{P8gJ?kewXBKxlU0OPhFE^Jaf_aqoL^e;n2fM7#BNHM!?J#!#C^#%itRYq44-zQ~2Jagc0xOJ-8*Yhx|2RxazV*?w>pwAP1X"
    "iXVnFQ#SkFVlnG~=4Xt7IcXU|MLz}r0Cwl)ekZ59VH6URB=mig{=LrU-C*}7IxY*V#CCfxnyK9K<PeK*6)<?SraGKdtJJRXMz`B5"
    "C2^qU%Wn&3CM)Fli8QU}w+q3$lqjWyk$Uq*amw{#d4)yrxA?j9>aWO!S}B6*%zufh?{8#EE<muI4}X8Kui?I3Ef->l>)vuNcI4H{"
    "b5mX^qk{Qamgn+NNxT#pUh*R6nS5b9&$xccDWx3im$CUoFHGlQxp~o_nEAvgrJ$68Qc9gtP^E=w29?UGR8FOGQ>tkped6X50i<T+"
    "obrsQ8K%^TUMk95QOcMyn}$uy3+2fQdKpn>^J$_}sM1`@ym%SYCxgsfr%*FkWqM)ql=M>RJY$0&-Hf8a*oa=J8F~Z-R!Vvq>lfWH"
    "@iNjc8g=4@GBe6tQ09U%mz24r%q3;!l$lfJ5oI1x<`HGCbY`xnL@}b5i5~7^LMaucjPX)TN+3#%Hd4e(Nhw^X0HEj$GcT&A>V;Ai"
    "4n<xwvCZhvScs-lcgED6F?DB5-I>tbU^MO}y>J?Cnm>%D7Ne<E(3~&KoG%G2)QpiHZt+4XG!`S1nNtd<6dHn(N|gks%qfNNT+&P^"
    "OY>qr=@&jSFFFsWx;WL&sT3zToNDJ(J2wESQcmsRG~8S-kfNd%jtTOZ;Eb6`F?q}<Gi?mrz`*51{c@&X%G|u@+DoE-B~ibUh*e3%"
    "sw84HvM3wZQ?#VH+RRKd!>N?6YXmx0s0Pss)urGF%1!HZL`@y#rno7k+A~rAIV|D^{N*>N_{}MPbBbS(Q|KiRLZNygUvf=4^r{rg"
    "Tt8^F>t!aFederx@xmyDc@)7=&mz}-(!a8tUQ9|sFD1QDQN1+8OGPhZdYR}K8qGW>$TTPOoFL}}nb=28(>2cta!!zQf=n}+2C<;w"
    "5HAFoCOJ_a@j{RpL8keiGlEQvDJSgY20sNsE(kL5ELxc2g&-FMSufS%sTOLH`EtO>TW6!(2qVOhJ-*zmJ7@Wc)|cjm&`}aPN<s$_"
    "2%_5Jh0swFI*4{OA_Z^Lm&_wHya7nVL#1f3i5KQkrJPg4I5mtocTNN==aomo8mT33Nj9t{{TO+OAR7wE`$?ge+-%~e9~rkPnnm?k"
    "-lWhABZ6q46qHg>N*N}af=mFQoWk@{=9*}dEYl*Z1-+E?!s(@<!34#C%X9OIiswF^F7-><RH~a%Qteu@6C;+}Bwgk(ADXO&>~sBz"
    "T7y|ukg!pZ@FPZ<>4*9ttJ5!9Dk=#jrJ|wq!WCapjpCS$f<2>SYW(PXu2YzP(UQFSM0uFQq{Pcu7avic5onGORxlU>97xtkPy&^w"
    "D)rb_qY=<rjTt&S$$3M-4-1Wu*R)&?X}KJlJhWU6X&oPqfA4FaZeO#_?Tpb-t(22DbBo^DLfq8<KAJDD?!N52QVJ^CQtWC))t}PI"
    "nfU+I2Dh1Ce{sCm#bGiFrV=ldXraUk#RpY4l_;Ua2*nbW_yEyImQdVLi3>_p$eW(wJUglG2qf`G)~y5$C1gOr0Bcb+TK-XkqcE$M"
    "gIWq|8B7%6RLe;IQ46Y6L`43PnH8s1Tvdqyiis))s+gzZd}`__hN+mP;(dzUfutycA~UNwqUJQ0Uq`uG^zx7Vs+f&h10(shl3x|O"
    "sR~6C<R3*8<kzwMI+kC@@~aYZ)kb1Gv5+h8&gi=^6ntWxq7rpVo-J-yTb~}LrY1bX^hO?#bZcG}$|e3JmJE>j#p)_tPEA3ltSKW;"
    "OBP+)-ga48FO^s36Hd9?`cA6h1y26&_~`BX{prbvzw#IS?;R>3FR>}@zqDsd(K82XmDkY@q_RAvq*Ka`pPX3IxaLY5e~Ge3(g>=#"
    "?d-dEkS6WI?$LX~%)go6)naCB=KWY2J5}1Tw!%f5UV5Z!Fx6@ZmPd^gy@`_*31w7;nhba6!FD@UP|@Y;^8R|2zE)jaDXX}{`qNsB"
    "OLSx#Fs7Je9GEbeo+IJ#1oEaUw<amUxm|4*I6C~S!WTv$ZE^N%Gp^{WD{V$U6+d>R0m+}cvwb`i<KLa)*YrSTQ2A!EwwbJLCfhfY"
    "fM&9NGughQH&R$QlG$HNYZEC$y#0UjO+q?(E5!);=dJwkM#4LhzUR+Q<cFzj!s(uB!s!Vf2zhh*R{v7%65kGxs2<a)O4Avqx)?Iz"
    "@m4>O17A=H(&-`7X0mx_=kiU$Jv_o++1~T_vc0mYCo=I!HdlQ<JyO8rADQKJhMH!mYIfv|iW9~tapG>IwMvrEmV4!H-mbpkBy+mF"
    "xW3<{&Iz974SUq4*uln1B)n^Ks^ePc$T_*$arUgCHs{dJ?Tuiw<Y2t^05o<114INNF15%{+clsA@H)MR61of3SjfE%sr!3C6R5lT"
    "lfeJmt^)&$X=KDS6uDRW%84Q|nFlZ(QU{Qe`eGF&*)33R**EjGztb?plN%}+Xitg|pADAev%%tg)+y7=5=tq>$411@h#_~N)QTe("
    "ncISlzRay+^9#9>&hHi~(r=wghrDn;;elW&`?tuhD|3aIL1WcDLJu6A){r=;=(7_EGINi67nq(AxQbWYh;3Ax)OFL+2t4aP$ADdf"
    "69{L3^e@Y~t`G)HG^b#~=EE(0@GYKO$vc7E11xyjID#oM07-;P<0ToU=OMVZZ{`j}w^j53-8q!Pj}&lXF#G0@+Zb~hHgU)sr|`W3"
    "N}j33B_0fq0*?|8j>ia(3Xd@!SbJD~I8PG~Kmm=)K&5bwmS><;8E91oYL(@H!T^N<3Ih}dC=5^(70Yq5mg8J4$EjM5Gqs%I8^bpo"
    "9p;R_fw7@03|+ywk$9*^=rcm5NiDj<&=rQRK<%F6bV)n_1zjmndx6>u)Lx+WLZ3sT_5!sRnJ%XfE9rz%pIG7nD5xDuY4HFQ)L!V?"
    "fk+(biwB?pkp&Q0qJbqESY|r0#Dn88!lS}tjE4e^LkRHz6upDi+z1VXzF9l~1r03Gz!D9F0$Mx(1r02912NK2M2iQYFhF5|!T_ZJ"
    "lmbu+Kq&yF0F(ky3P33UMe($p0}~vW;J^e2CU6WR9wR&|Jajo#`v}EHC_X~*5sKsRMm$D%RCtW>Kye^)1VoO2$Po}Z0wQtDm{+K%"
    "LPZrSs!$OW=HdbVkBTZ(RG}gqMT!TYprQ&DRj8=a6=^8~BUWL=DvVf#5vwp_6-KPWh*cP|3L{ow#43zfg%PVTViiWL!iZHEu?izr"
    "VZ<toScMU*Fk%%(tSSHn7C==AC?%kjfKmcV2`D9?lz>tKiV{%rG0-{&TE{@^7-+>Qk$6BO1hkHU)-lkE6J7BD6fG<Rtz)1S#}VQI"
    "C|W!NTE{>ujxNLlP=MAk&^iWMaquA?fC99Rfz~n5ibE3d02H8g4784cR-BrM2cQ70W1w{mwBkG^p8zit;AH~5On?{Im59d(j|vZn"
    "oWKigP{adJfR_pIG67y-?j;_80=!IMlK@7<z=#+a5d$M)nKsUVr34re10!N!M2yTf$gl%YAQplVF*4{vMcOn&8)j&;41HLnO)|7W"
    "hBn90#u)k-NgHBlGYoBnp-nL8fJs|{Xd4i10iul-^r@7#{m_;l+Kxe6edJ_hqEEE&fS?P|U^WcQhJo4Wqh$tW!@z79m<<E7(Px+p"
    "9D#u&FmMD0j-bz_88`w1M_}Lx3>-lpOEYi;29ChM5g0fEozH_KFmMD0j=;bX^m#P{M_}LxtkgSAz1KuLL9ZF;H3Pk7bkL7>f?hMw"
    "YX*AFjJ*?}pq(7;<Y=cc1yE2x;28)!1A%8C@cML~fxt5mcm@K`K;Rh&JOhDeAn*(Xo`JwKP<95&&Oq52C_B?fp`h#xl%0XHGf;M>"
    "jZ8q<87MmgWoMPH0X+g`XQ1p1l%0V9G7vxp0?0rB83-T)0c0S63<QvY05WaT0s_cD02v4%0|8|EJQf6yfdI0xt{vm9&u&2g83-T)"
    "31T2Y3?ztw1Tk&e1`@<Tf*42;0|_cXLkiH40yLxm4JklF3eb=OG^79xDKcF=CyNd|03`>M98h540AaR(Fk3*FEg;NlbFl)#Yyn}m"
    "fG}G?nAL`4;sGcOP;jP@>8&|7=NY!=88+w{w&)oYDj8HN8Mf>hHtiX<?O6dRFww|LKq&#G1e6j`N<b+Ar391`P)b12mM$<C$vB{J"
    "K;eMG0fhq!2NVt{98gApG6Iwlpo{=z1Slgw83D=&P)2|<0+b3+DnO|Kr2>=+P%1#F0Hp$y3Q#IQ83W1~P{x2V29z<Ni~(f~C}Thw"
    "1IidsCV(;llnJ0r0A&Iw6F`{&$^=j*I6casf5D^$KhlPR+Dxz@(;`e-@FQ&=sEq@)X`nU?)MkO&C{UXOYJ)&+4ycU*wJD%B1k`4L"
    "+6Yja0BQq3ZT_c?|Fr3!HvH3Of7<9zoBU~mKW*-(js3K#pEmT<W`5epPn-B@13zskr|smlm7KPb(-v~tK2BT5Y1=q$8K*7Ww0)bl"
    "Zqv4H+MrFFvuR^CZOWz%*~9}-Flk{CEgpb^Nt<KR=9siFkrod?!KBUAq~#z;90ZAjAaM{R4uZr%kT?hu2SMT>NE`%-gCKDbBo2ba"
    "L6A5I5(h!zAV?epiGv_<5F`$Q#6gfa2oeWD;vh&I1c`$naS$X9g2X|PI0zC4LE<1t90ZAjAaM{R4uZr%kT?hu2SMT>NE`%-gCKDb"
    "Bo2baL6A5I5(h!znN~4E$q0hPL6A5I5(h!zAV?epiGv_<5F`$Q#6gfa2oeWDYU~nP;Wd>$MPK8OpLI4KwygZDSDV>wouPmxA9saR"
    "VNK}=Y3KYy776mGUS8D6xBFxXHy-0ajhs2rk$3WgW#1mZo1Pt??!G;EcXk{u`;U8V`VofkkMrH5>HhBiLAZ3d(80U+)8mgv$7cs0"
    "-<(g?0Wgww-yQt#u{;4iKAP@*+&>WQo1LBRo=x8$e>^=9Eq&K~ot^ETozFg=oF1PY?;RhR57V>Vz1?G(zIU)cRXv+o->BT~xd1o)"
    "r_3w9zCSpf9!~dmKOP(%yqUh9>OQ^L+1q`$cW|_;+9`h?zde5^^2r)rAG|vdWv08QQwieqVDJ2NcKq?p(eZ58Z>9ec-Q7RlI|u4t"
    "?3jMYya%tRo#_TqcA8&@i@x1=VxVRRANP*mowdK7?7rEh8r?6)`=WrT{*CJYY<hN1=rw3RJ(!&w&m?La{7Xf5gJB;^Xb24G$Pl2D"
    "avWq&r>}MQ#mh%)RP5&X2(gjXpx(^e`<rePvy=nc^TWuo=|FqHM_B>#fO$>eh-uQ8iQF&M5`R0tY#9NW9u$tbl%mKW$)L#~%Am?1"
    "%b?33%!)aKH-j~UGlMaMFM}<ED}yP6Cxaz}BZDD>AA=o(8-p2x7lRdp6N3?h4}%SZ3xf%R2ZIHJ1A_sB|API3`-1s`_k#6;^Mdh$"
    "?}F`u>w@Wm=Yr*e<AULW--6wO+k)AG*Mil8(@I9`jnUcs=61EWxVT<D=zw0kUJ2Vv{gGvVC<z;HIo|R=taD$K|JZpYu=pe6?J|z9"
    "mXHn7^P5tp1B-fpzAN3~54I|?K<r-LESAzoPMa}4xz%#osrTb-6{xF0udeB*)OPn8yKfcfdpOP<J5tNr$phQdmNQ{k^|15!24x$0"
    "UVD6Te_LM!Y}!+rXG>p6_Oi}__twyoItv?f?ThPLEr@sZMn=dBm~)C%<18{~(a8kMe7S!4pWT=L%wA4D{LfC?PJ3^<FPfJOyzGW;"
    "d_!v2Rxy)mS>mt!MfJB+D(7j%a_*L6Sx>p9nW8kyOlcKz?&L73R#9zf3SO=6Z(ZjzorMci&^Y<+FX=QoZyJrba@1n+Ypw?kMum%S"
    "b2)Bfp1sU+@z3sSPZyj1$#8i+=&-tUb34C7q`J;B<==QRrz=(`tkgfX%Om;aOd!ho3Wt8hOQyc#m#hvEMx>wcjTX&5i&b<dh=)mJ"
    "J1&s22S}L$g!cg9DL|?oAXN&GaSxDj3Xn+;kV#s1%HiE9Tiq##cgF{!96!2H0<C}Hffgju1H*dIq9}U;a?9b!E!%A=AJ7&9=8Ili"
    "ch0)fAreITr`76uUN4(ZjqgzLb+NpgU&%nEeyygjl)dQ8UijI|&g`Y1op)yEe)e%^_OYKm@9t}EI&1rQjLKpomuo62IP!Sk00!?e"
    "zx0C4DOjWzES!Sn5OKjS$kPjQr{E~P;K-Fj(hF8j!Et)Qu{(|fgsFzgplCiw$a9Jgm<72z4e|lQnU|itHlQf?M79Cb)<sh>plIP0"
    "9e}37MN>IMNOo%-4JbNti&g`QR^DvN2F*mTFdtHwyM_6Xnt9f0_ONz0#TT2+VSRsn7v8b$E8o9Dv|KM%)1?Y$CLJuE&TpjfdN;Sy"
    "j--EG>-T%5tkDV5KjNSD=8N@xcJXC?Q(FnrFX(hBZ>mY>oyza4RPu-&-rq0&e|vA++{TWpi~bjXJ;{{%O_KA?@k^F&IkCrfa!&12"
    "sZ>W+98KAhBgv_`d+z%0m*hjR`QB`)l{nd%T9cN$Nst6V00cqc;Eu;PqzIxnlWQS2ydmN#2K9kA9yNs-HKT$yae(WU5jWTqAlOL6"
    "LT`CJJ+iwe6e-1Xlp!ExP)F^T764UC)x!fgtK<-Re9Zs7D+&_hZR&Bb-O!V6huu6wA3b4gd+B|8aNJ%7G4)^H>SrPXSHoI@nf5t3"
    "4ctB_Cm{%NFN08leS7JAI81Oao%IFu?hEM&!OD9>xE=wwH@q9E6`X*)d&9qMrSEAlM&o<m%Ya&9QTH;a9phd1GS1t54emB=MCwc5"
    "v!)w2`<|^1!N7YNmKG<x_hAKKM}qwKJyT9_^uDL7d-U~whUg-%pOJM+$*`Z<QupTfGglqL_4hheJr656Q%65CnEQyBsWEyPh6ipm"
    "`#?`Bv?qN?PpX7BF^Qg+!}`>1K<kKlCvsr)rq|gSYxb<q?WOZSEt5|_lNwE7v1i_BXH5ISEV57aJ_OvGE~l5_n8`tU83aIH7&&&F"
    "93(y37aFjAZ?UvQK|N<4TDPSh>StLhBdm@Yq`xEUtYxf42mbzB_|@gyNAA^s*r548l8YQGRQ8eilz3EYddsWXm)T0VHQd%crNiW&"
    "4aQE=o1?EKX(lgkYM@r;T|fVIaJN`pdRTZo&7cTYsA16QdrHdH<Vlmsyp7y<v3#%JHb`}a$f|<mjpJxz_hpszFE>%@;!?y8<Hj>>"
    "=YqF3L|jgAOVfM1{8fGHD=uH#rJYQ{cJjnfMqyvV^FY@1k(>SZddZ<g%FE>+$juqgj!g903?38v>c?fN^?GN9{Wh%(wt5xq6u85Z"
    "O<(sP<i(Tgrl`B}wcYj6$xRHAi7YG7^{l_H?|mX%+*miEeg=lJ=ZzuDHWSZ(Yl<~>{HBy3o2@%XL&nLF%iGhFf6IZm-~!WpT(35>"
    "`6@Cwb>qr>_3l8A!l;*O?(A7t`1DC=aK?zr!olZyJsXy<=Zkvv{~B|`hgtKBC{w1Cte+l&6wBqVk2$8~JP(O{tC&OBP6~5dCvC}~"
    ">WK(xDhv0#hCIP~X8Frg35X+2$YLJ7E0USnD)Utxwrg<C<_{K-feAz};6Tu3ra5J{rt76MUrm1Y*i_xlHf*iW*0EIcJ*QlMbPVV5"
    "1m+Y0o1yu!VVx>2wvqgkXB3|-#4U-oWa8g8x2OMR8|RJMDro+mPMUII?O(U2C>Mp#=br_Y#*5M_!4&#YFThcT&j>6nxwj|7yOD}r"
    "rxg=ll49CM*PtS?0-+<ZxK8MH*};ppLD;M>Z6sZ4(QvxdaTu<DU|s>~BoU_j2$F5S^D@QEB;x7g7ef%s`vOLh#pA!6GW-I9E}^Z?"
    "y<<BKQ?Nact~UE1yO^<Gat5U*<OnGs45*Q}!`)UX<;|1jBb@)k6?n&f0GcbOUg!PU0o~ozUyJ0pO`2R|+(<8>g`{+uk4!-kr}5j_"
    "ddfq|>o_h=91C3#nvfgN)Mz$Efl1beQfwPtq{hC4L6p&JG{rUa^@$wNGt;chJA0mMe9uypkolvb(&OdB<Nb_xxn>A-LZutXew?k%"
    "nXRmT)b~8}YqZGviJ_i1!I;(Rak-*Ju3dQ2i_;NY&`h?5sgJ_mJF74}KA5mPo5mel)E9eyR$-HegvpyRYad~ce5(Kw#FQnv9rXdJ"
    "CoGQS8z=ecyxRUKz<_te^VY0|EUTsAG4efoQ4G9b^u_7G@Gnz;5h*cXy)=s83%{3Cd(W)=u3LUaX4opMS?tUFoGeIuM}{FH%v|N%"
    "F6xc#ZByK}4{0G=RiJEW|3~&-ANg8|8B7um5siNiyUs`2X-g_b{WQ%eX}-J-9@pWnZnIK+9nkO3Iu~j!{C;d();|_^ijXzaOv*}N"
    "JmsU8a;($|#t@KRLC>xb%DP};m+u<PTFpf^uj1)1EF!`A`+BjME}QF<t_JD=bnG_fh5Q5mC4E+*R7c)=!ZSAonm(>3Q`tc{bD43R"
    "&J(aTsn`r0HGTSPzJ9DXG;Zqxk74p;+VIuve)gSbhgy3}D#o$qH0j$ZsT^Pjv1EAey4H#v1d`$TY2fqm%CiB{6~d;7qc_rcR?E9u"
    "rKY*9*TD_S_xk(nKCs9P(UoH4`nEY)t_joH{c^pG8QsVe@W>dh9jL`0zQrKA6&d;ttSiJif($>lE8&{3vo@Dt&foWO-*>sb%&s_#"
    "eh-JR`#XxTeE3Y+;6D(7I=X&0yW<k7Hbn$JHs3t@D>pLg?BR}o=!r_;;4zi9v<_Qas+6$BP24b;iSRtR@mz7{J>w~(#tQ9Xd#lbG"
    "C@T{EsZRM7o)tc800Zt(VjPYs)3rCtw*U3C2CZ^x@hKL<pTKl~;vG4flD*DPqXyiI%j-o=Rd^$Qe}#{pcFZ#m8z<6>PP^8p`PK2)"
    "INbAk%ks|?rVXw=Rrwi;sA?$UFI`PhoTU(f`Gky+Xg55@0m`KrnM8#K#Su}ct=*7`aL+5a%kI77LjSXZf5r;lej#2pMK$Zgr^si|"
    "x|F5(5{v-RKR@pk>c3O)YS)cqs#3N;l_gOd+q-AY7lx%7HwN6w_&d|>*q^Z<cn_srf%TuXnZ7uEaNZclH5#>&kM2ZEBJ-Vbqu;;I"
    "?Q-oW9PvY)xH-e46xbbzc|@qxY-Xai?r7iU6ee|KFC9~jJ-a*W<z0zk1%oeLweV8{zwaV@dAr=51Rf)ZBHO8(bT^cY*C)lqnH=@F"
    "w#;e*MZYjD?Svw+8}!%=ImUiRkKwI+BttG!x;VVIopc!7MprOTh?_G{ckfOo%#n?|$4hH1J9ul`jP*jQjO*cU*uKc=YI&e{cx_&%"
    "_Aix$G5DNrbZ;}iGNnuw9s>rEDsE8xKziMpoa8~}C(YgyyZ+HiT$x2&)@8)4=ji^81}!=>KAKb}+89wbg+l%9>WwJ2V`ueeZgF00"
    "q<P+XIWYVT8*6gZ4?y5t?{Ul#gn=ao_7t$HY|94ZSu93NfcREp$RP0xi;rjT+5S5VBiir(Dk6#O4uJ)b<{8J&%H<g}+l+1^>Yrg^"
    "YYZMOi%KN)4wsZ?4I$)7k7aKhCTAzE6@Ud$_fT1RK3Mv@URQd@tc+Kd_WGfrcfa4HKFRAiE62$sUw3s%$(#D$_4?@k>F#MZPbvSF"
    "F$@Met*o$VCwE%jvTQ5%hOv^h0L{2bQa=P{-^^@RIM+mNOojjI+*Z@^2gwbRzcSgenXPAyON7tHX!uK5ej$b_Oq~34opdV1k5r+Q"
    "vq1A&>w<W7`t51{ICGnBu7a2sLrep{=|t@}J@oCaZW#*5bv%5OL5|_i%1vBDzJG;<CSdSq0{WQ%e(jYnS&=WvV>H?DWJ+GA4byex"
    "AdrDcZ;YGYLbpd9Pr|nAWxe|8t6&CAvB-%_6M!<bm*r+V5z99~jG_RTwWVs_so0#FDGNw6bUsn8Q7z*Dj3Xzn{Z>T+`gP~$mkHru"
    "p<dTaUqy~pW2dRgQBAw&;f<@Xe0-P%%%i4HG-0U4X2IE>VX_F^gJSKz-^}k}QgE7Pt(in@_a)7bJF(B-o>*T!7Y}mJ!Tjrb72COs"
    "_5Xe`-!u+b?Rru4#)z_OJJkdlVz>L2PfSv+Pk5a1HJl42Y4E>yzkw@VX9=7zPMIy5_cm7F`8rhF;B{<^EZ~^B9P7=8`C|HXuSBob"
    "EdyVGOK#Nx>P~UJ7N!U5nvwlZEB?7&*#5)1QRhzcca+&DjD7D)+^IPJ$|t}>VIQq=#jpCG)y-X?@Gg6obIp#Dkh)L$*2HjIbvD_N"
    "3o=6E@?O>KqR}ZicQ;=kqK1P>@h!o&C+@2G$`!da_J-6oBk8N{mta?ma>MCtJF)+=Ra4$J0Q<{#GAp+miw8T{!kcsC4-=8fR#%Y+"
    "Hql(ozIdh9&^F8}`F-}Z5Qzuvs943o6HuW)Cs)HfY2L2;LEht*u(VGCJpBxCU|{}6+|SVOYIxVQZN^kqZJ*K;DsElT@E;Yv+ASu9"
    "02ICwqr!NQ*mpv3AV$X`_`U0zZ+GP%_+~dTV8y(aNnV|-uZF|<Y|3*WG#VeK+j-kTlgbh`scs63)`2fITkBV|+b3Z^V(W_mH9JyR"
    "`c}-^{{xx4Flk*e_E#?>wvUs>9;VsA8cY!Y%Gj#ARSvAi&gv;$9umLIvqQcb9mU!#^8PwOR5Wm+#m-js;#>G0w#CV9&(T3@gqi4^"
    "Lw)t~<Gu5T-q~tbp3v#;(5iKTWqaib$ui@as1-4?n=CfJo%9M4UqAufn>_m2gsLA)giRw<z&^;3mOlNQ(@R2sEf+jK$?g36A4>XN"
    "De18}I+zDz=Cwsad$tE&fmlh|GmMqw9>FMEe0YUk*SCMT{BOH9XE^%gbL>424RUbJ=<;e;zr#)nT(U{2=`_rVCkO|*gIiI9)WrCB"
    "ch+sRn4i_!3YM7cOJ=ycwg%(#ZK=qOf9>h&)V(3|CU8Rd(gRVyism^Dbk6~s{3Wlpxfg+e>u=hQKmAe3BLT}1Ny~_R-gqDzCvN_4"
    "PUQ5agn7Of_!z0LpCx)fd5-+-MG<uX-`mPq$HVl#>_XRGdOq;Ex!WSo%rmk*4({3m55J7|QMn%u0v$Bd+HBv`VDKsDR^aa8r#c_2"
    "dy9ceL&?AlBKDGbH1WjVu7vgFSdcdS){*Z{;?J6Jx}wdv3~!^&O`g=#&EpuBolc|#y5CdqxO?M{svRaxAhtPs)%>aqC+PNwfFZdQ"
    "bp`rS<Bw)0(~zL08MED(c0-5mrrjZTj_&Q<wtnK5{ACybH{<TJ%eCWRz>JFQbmM0Sm9TX1ZyTWu7zoz(Gj^0*CuT-4Ur5V6g+62C"
    ">d`#nVJ|#I9K7rCZPW1G1jDsYUro=&Igeh`Us3=hNr)_<v-v~d?knFG+sXTWm4h~#B8j5l6p5`tVu%o9Ivd=(E63V7ijFt?vv`81"
    "&hbkcW^Ckof7NfU%7d`R8t8?l&-LGtkm#}cGXG40CB%YywQGJr9at=`gQpwIho?ozyQ_0IG+@|T>sOPtuiozXa>oWT9fWN=R*%}U"
    "?nXMIJbN8B%xY*I(Bs*;9k8#Sc|vFfD%l}1{-`cN)rIU%>6oAzEuoWB{N}9#jwE$88b0pTvkBi%!m5Mr=JqcT5KJWT+&ZkErL@@Y"
    "@}cm0&j+<hd6D93P&e144hmDsv~R7Sq>u<)PQ^@j1MZub5N){e;hx{Z+eML&2jbImff>R0TB6@Q9~3ov(bgOJJ!dO>UXFW7mtwYL"
    "0MeE3r!#>bS%7(TPjX&Q{JDb`?9WT;+$qz)`D<U}7LHq0eel;~6Sm^f%Dv4RAEWIWp%Ox^TPSR_q8$*ZQdTTO=4X$A(CL9@SoB&("
    "eci|X!@9YBg(&xahBAXU|MEn*^v{>!WiGC;E8yh4V!q6rOHu2_jBfC^S53^42fYw9@Ws>p{m14~j|`4~BBSwpt_ZU=ea`lXc6KKH"
    "T}wu<%(rIa_JHq6VKP!vX(c2=Oi8&#!BhGE=wvy4l93qF&(gOEpw})s2Rp^^Qv-<zWPbf@_TP0&v_Wy1ZeswXD|W_P<FeJatJ#;?"
    "O2}QW*wuxc2G|TTWM_gfdtkllnyeg~?f*&h-5h?BkG`)|3i1M86YlLHidU;KWl^)oq|%zF<UMt0ArINCe%c(`P#tdIa^~bV(H+0m"
    "kBn&K8Jdjnavw35@_XBQ<`BbA$^6*sUFo!YcspD<>~w|j=X>M(u4rFuMds4A=%)~RTQ0(+goUQDikn3`t{HF2B%p<@hx##mLd0uo"
    "ep`X$O9s<_dZ1)M@~7cTeEUSEIr?o3Zc{ThyOz|i{b@-RtM4RPtk*ijxvv+?8~$PTwDILl@}>E5vIv<$f%#`+>3K5`dB}L9(m$<_"
    "_{L(sT!l5)>3sFHx-;wqrE8cnOSv)DSF?JuTJbzpw=IxlF;5&@Yo9A!wh_%H7T$rEIAS{ceXP_i55F8JSy-{B%s@JkqT7kZKmyHQ"
    "g<ZIgnEmk#2|LUy8V}I~R-u)cJk)n|yy|)F3-$iP7tuG1=|mv?(=FPzj_QZUI5D$HpNUdYa~Lb6dBgh)EqI{9cv~B$@P20+K>W~u"
    "i}kheIy@&|G1;(<{Fmh-R65H{-S45E-v^2g?OyuLE>2&yawp5Rw6Cnw>^{+4=4Mtx9!IhX4Y7_n%GA^4!}3-)irs25@ko6&Ds?r&"
    "hs<HU;ztjwz*F4Wsd~-3%_p6(Wa1(PQ=WnQcT9pI>jp{41`QE@M&DIBaPs-Qm%Md2CUtYmxv%$;W=?Gi<sRDzUE(`a9=OqunmTLj"
    "xS}D0^%jH?&bYzp2`ARaoTtWy-d}pct)}^pPVz@5`Gs_np5p@fA`$*bX0X+g-5&?}W6$_w&-i1{_*wRheeyQa$NOMzoOVw)^<!;T"
    "<B84rTN7FzTJe6E-E{eRw&KwqPsJHR6U^W<dvVaJx&}B9n4`7{Z1I|$E@o^0rqSzu(!VMnkBn<;@g9ZT1SbpFN`6Q^cU$mU9h#i>"
    "?qNe)U}1l)cz9ub6$M<T150VEY*61L!BoX+`);1G(%<&t(j8g+j!+<l)5Ubg7^ik}i}%;H9i~7erO{nyC{c~&GGpHOiujptdcxa&"
    "v%LRC2>0iYlt}@N`vHER-^fh1PPH34&Ch4_<;H`_Jl${Vqb7%vF9v2R@8(CH4>KK@^6;}>>uP!ZbUVA4K0Ve`EzFJk)>1~yRzi#U"
    "SPrnkLh~jVzA$#Lug92mP9m1p6kz70(e0VQ*@`xFCw=a3mNc@F`7$)mLcfTt%vO$SKw+FuuYI~e$jd@+!vw3_$K76b%k-k-!=&}l"
    "!c9L;pvh!i6;4p~$^354li$D->Uw?$-zbw=+|C|Yt9+=8naVs_A{=;x2v77nav!9>iX8Z9enLH|f1!!~=&{l9VY!KGJ(qtC>XNru"
    "WY}}EhXw-VH)-P{Ifq_&odZ*Akmp}&dHCH23J<!TRv9zhgrnaJwdiyZA(swUtdgijMY^|>@2U5f%hgG}spGxU!uPvr0i3ZCdFc(V"
    "m?YBOfY+M+2<0v0dTbBNO+8<~UOlz<nip--9;(7I`r61yKazrz>ktX2Hv;edXmNYZ&pyw2sB$<ByMy<XA?k#G@!Ge!0zS{@-=5~T"
    "X&6008|g!JdK{~9kDjDq#_u(TAz73Z9uQGeQU#MIii(|hVrmT{sMPX;oMMIJ#N_2^ifZ)uPA0u1BblhiZYY&@Zqw@-_)BT;qm}Qx"
    "llb5&>-JIIlG0gSU%o`hLR>0%e8~uDqddTy=l}?{#kr_+wPmhepg^Fu2wKavS31A{N-snt+xhJisb5Z2Ly@=Cf48)8eWiK9&GD+Z"
    "y`u>AB`m4!%l1CGED+4CWCqS+`AK^62saP*W8qGA&Ms^b_WhEfp<NZhF40%cci%rP3hm<YU+27aV|QYtrtt)$4SLX6M$>eyIlK+?"
    "p<t0Vv{?XjN~e5QBRAqb&OwooC}vZTmy#m|-HqecshU$FV0(mg$518)XNpCk=f+bw5;d1?-Gp}C_LL3x3?*QxSNx)ZV^i|Iw`@P="
    "BuVp+@zNWWr=18?>|wX;S2vK|22qI9!1{|iP*V+;hF#9C;J!7qnCU%3@pKtJexxEb<527A{8rrrv|e9u^~83{Q%A-47|2J~z@l<#"
    "4Jez+$%W0eo8!uHhzemSZb|8DbhvaH?qcIfHe0*>)pU;CgmoiewS%n`!QFbM86vQ)ow`$mi&t9oW*&+tfq_1YNo=d;9#9z4L(fVW"
    "k{(TpsCWtv&vw-a|LvxAHzbUek;s$CG2L3UtKiV+)xQpsgYa|;=dgE6_zyk#H}2UPzCsbR)ycAp^_2{$%0eEl9I&JNmf~N_^&_Vi"
    "{We}q<D5uNoTPc0Dl%0KtI8s{($n2+WiR%ahM1_O?w|<mS5x@5k>2BmYg5>rN6A8Yozs63s!A!3gIGBu%s?ReU!!NS;csT^+4@8Y"
    "^m-lha+5;;cyiK{+>h-M8bS{CX>S=d?WmW6o(=bx<f|*L6N$Lrg+$lEST*)d)5eW27U*7gnX&Gk#Q|szC~p1M82P&68;PaI=Dy2M"
    "l1q!#8)2-X@B_DXi|+QiM{9}TES%6aMuR^GK3T&CVhJiU0K%Zv&|rJJ#)IY=?A)vx<mi^riZmEM{Y_-^iklwY&Zm_ADD^6ivApA#"
    "mbT!V2Ak5m_Y=63Za3FCixKAMcVjYL)ae%1P5erlyrcd<f{JXl!+E)@qeGjw&Y;tN*)<95-8V_0)Cx`HM1;}`c+Vef!C`bLusM%!"
    "i2@MZfLRgo6@X!!E{HRSrFi45Zc$y5*~0O&uxuF3S;OUOzTlbQ?){1ByVxu!k5v!WiiFM7^oNPF$DJgZ4~qtm3ES5LtVrJ!Z@0f`"
    "lVhgHI~G2R0VhV^@P59n$@Ts6@a(<YjF9ck<3PR#OHc<xR7ayxfWd}YkV&?Q2GkfI`Ynw|zd4`Vk~5`ko;&cbE_Z02twAA?rzRf`"
    "hZ*Vr7~4Z9ry4y+LoX(YtJzeB%WXGJu!ZcK(vcm3?_V=L_&yKbX1<DcB*8(Xv*&P%!;v=>BCQ9jte*C!CFRXe&Nt+bUH{7`5yF+~"
    "&0doUx!Gra^<+YA3AdkZsvpzst#dXXGd+keCkWW<a$mQAe}24^Jy>>kxn;XmfE&|*>AO_B?K0$$MOUA7N-nil?C?)A)P3;Cjum--"
    "ZLE!vbs<FgVkbBdpRMY}x5k4kaK(hJhv1=KA9t*6D{?<DBl)2FP_`&uVyjS1JO9}t&T=~s(&EaiRM>&_Wrd&j#-umH->@Oompm*6"
    "H!{)=+Y@S}zUSIE19LOu9%65o_p@NxHpTg)$>BY7yQtsXT*T6Y{LFd#dGj&oFdu_$=fk+Zpj)F8ubGj*ydNbU*Qn=Cgm<fuwh`h!"
    "-MpCX$W1~Acn8-Fn_lN_>fsktJ&fGjNV}Iwcc9(<pzYZG_=OKD!4IAx!h+{ug9Ed?*^e*J5{5&U?K)o63nN^=&F91U=Xx;>yS&zS"
    "V)>gkje&XBx%QrLeDnspU&r@qTkL85Y2|e6q-_!V&Y85*Ee0N~fv-CM?E!1qNf8%NjD0>7t#r{%mF!}RduG~XQWB{ImD9Wp*y$o*"
    ">YcvRHQNC!mb+=JNx4==R!MNkbtpc^OV?!3$iz_cKW9_hTrW@S`Hgu&w@WSERFYJI5Za}Vy2~D}V`B|BDleC-RwJ4RZDzHu=-Z|?"
    "U0m*5k<htKUG08#TV3aFu#M)J{1h#UYqXuNjW^Xg-W_i$Cfo;i>S!44QZ4PWx_e=m-^G=6JfegWP{}*PNf*!W&#l|uZFJw|?s-$I"
    "(*<<!QhvkfNMzZatvcRCcLNn{akHGasn<&Ew-vjf<E7~)C_%T1Ivs9#Pdl-ypC|+P-HIa3d+J@UsdpVd@;IkmQ}1ws=H99PQGUH$"
    "{0l^YEW^U=&!M~c>K60C`(7hs_;qs-<3Rfj;z)^5umQEdbnWM-58MnL4Vr3t56^ihmPba8_4irWah6gzkU=>VQggMmOIR7Do)id%"
    "*Y{^;?a$IP0AG(^UtD{#QSol@EmLF<zgpS_Dx<&?0g!#LE_Pd$M-Gyy3wab1b_oX)RKSl3?JF?R=Kk#StNL?z@SF}0no}Xa)i=IT"
    "_1%QInXMk?i{%XyB>@(g;weq`#*UZOJ=GXug$`z6ckIKi+MRUWQtT23j0%aaE8BC66@BYFp&`%X=O~}|F8+E7Z?gBp-(OwgTJ!pI"
    "B(625KS$y^nCMyJCb}{H5u`ut6h16L2R~YZ{%)eslxw=rrX2hq&&@xcn|t!y?E6@*#d)(=Ps<nf1hhu=?&fOQdb0J?qzX?-FMbVt"
    "Zu&8?($NQ$=1X$WWMZ90<}1kw^kb7*?ngOvlEVlSSWJWT=AkeGr!?h4@j4l*v_gbE?UfM{kw{ao5<GzCLjlXTihBc%1<E#&#w^@^"
    "VR)$D&F+@d`O=$GfcT^I`}Whmfh~_CiI!ndew*kuw20cC^y(qO=UBEGVJ?<kyBO=$F5S7TZ&ySM-)F0}1&>=U7Q*am^`-gHC<{yC"
    "#!cB*9^o|mjKwXb;*@vNdTF{<&^PJE7D&D^V}!)!{&clkdQ&F3zA0A@Xq5?C`{d<)TCcA3D=qeL)bcj?rgkL2Hi+Z~V22x5Uvz0E"
    "6*XP_YF={MYkw*nBa5r5W*Ff;tvTM}Z53C1*UL!Y^q!I5=lQ*q0=v%KN@O^(fbt46{gupv5|}pj>9}4@XZLjzm(KIrtz_g+X)5Wj"
    "Js9v&2fnz>OQV~U<@Cu8?7kb;6hyuEdNY|7PeyT@M#*wk^F3Rw9A6YwSj9}%hs6tt^|jU(m{Ur-es<zr1<v{~ob&yVu7wxBwOG{p"
    "zqSj8z+5^`QNfQM0Dv96?{Abe_l!(s;*7qH=s(DE)}?lf&~blQymb3JZAjS(?hs0h<#B-1NF8yj#oO3?W7zIWNt~$J;``j7WPu#}"
    "C6V>)an59yP^E-2Qm?-XNx7OY?yv~{W`7>M`cL4FEmy&0;s3CvpC0&|jDg4xKK}htznS}XxtOylu3PK9IN-M}->dq<BIPZg53-D("
    "EwLZP06(%Ks|Nf>US)$y{>bP}IhH@h>J$CQWtluvKjf!eeah)gL2n9rQ_435HCm`{P_2w=WmGFuwVEE%r%HVyfYgnwqB2A3hN?BB"
    "A0sL}qBmnItU7k6eo&b~K|h96SbaK_Z>Z6X>%90ercVl)nS4Xt$VX}vs!T~gMzYLU;YW6(XfQUUAJh#wgA6Mr{TRz1vSaMWQ2vmp"
    "V?U^HPK669Tu|YX3YS#4q{0;yuBh;k3J<C9kP44v;YyN3F{B@da=ME{dNZOoWBe!%OCXBPHr}uwCB3QS8vta3$<+@rQt^Y{2pqDq"
    "im=t}&|I*t(s0H!oG}e&Ov5=O+Q@0%OZrjKbQAsLL|QqKRzWmhD4H(`E!2&noNo4m-q2hORpE->RP=_Xprl$Q!6`F(LwGKU63SBj"
    "P@m+FYN&q5G8MH|QR@}est8U+tyk1~r2tZ+74@g0>8?iV2T=lbbxci+3E((aZ&VreNzspDAeh07*kG2+A7!R~$ZnLx21{atC2_5i"
    "xK>GAYpAifO44dcMB9+4B6X@I+ZuwQ6{17*gW3{s7z?KbJEX1-GgV#H68$+8|1)I80|d<<k?}`l{1F+yp~#R+9*jbag8#@Q>yWFG"
    "Epz#x)h?GAU-koI{j(oAy~!<(ptxs|$uY^l1{wWOZwmTR(hsUCmj?SWq90@WaVUS#Y-SljCYsDLf}9a#k|P<BYnBn@j38$OnJAei"
    "v7qT-KL|1rIdLBLgCOSwndm>u2{H+$jIfg_{1gPaAjl-MXkoG+1i2u{a;X;kTByaqRtSdHIvZw6E0J(VmRxSuow58_?@RTA&`}aP"
    "N<s%Q2;$o82ce@RbP(@obc@R6F9VCwR1H9y9;!u)js3_iu9Q{Ov5GoIk~<@Yl~p5)g*EC+=BPNiqXsF(XjED1lwyTdJ5Q9loX+Ls"
    "V^Ha=O=Ev~*1Vw~IdMh>rJy$jy(#_Nlkp1x<g`pb%1m-kQfeIjTF{S@epK|MVa5bSfy*-WiK=Hd!!G5IvT0OyqomfQipQod(|J2D"
    "p*}Q475}f~C+ZEztst$VAT5YZcP<~|18+|Lkm^xMC@BRqr5}|LFrrfxsFKNP3{1=)eb3~ZT>g-{z4%0Bazk3NA7fd4NM(j#K1^%D"
    "WH4~xT|>qaM43@3=XNw40<EKQj=>&gRl~{83W<={v~JF5-JGd1v~JF5L7$EP>~z#lr}qs`pZgkRvs#KsaO$4Dv6pzL|9w7N+-<%d"
    "yb>lW+FKk+)74)*5*qvel@4w_yZ>s0xC_I~HJC!r5ITm?FN8o8!xTD&&?kg!6nX@7AYMa=Nuf6gogr&Rh9mBzwgZsZKfG<BaR_Y#"
    "ng(Qy;L-daF*yRWVmXMVAeO<QV4PwZ@qfgEDg_ha|M0>><O=aB^Z_AFg(MYHRER)9Izn;^sVRh@kb7V$f}!xjf<^>QSN!WR6N{ez"
    "!@mk)Bi6u>e;x6!LfniB!4vpDf+_H?WBzr_zmEA=q3wzt#rRM|F27VGFUe4bidBk{)Tntge_ZxX9;&4#hr;B6ADP5$u>$2Be;i8+"
    "$ZWd2^Vbt3Xw+48`1#2^X8(2T@^-1d@Tf5AJ=Pm;m}fZozZd6kKb%Z1KmI3sQT=^DHTdl|aUQ^(+)^yho>uuiwNq|BPpN6tGLtMP"
    ")>QGk(&nF|Y)2kJExQrHTPNwzt!y5~Cs6*wY*RDJSkKzAG&Y*l6LR^hHlwsyS7)x(Ff5B334Rl1D;&yj<m)nGqI>&oG(lAt%iE{>"
    "W%^n*aU~q(&g#!AHZQ@MZNR8%hQDCKWLnXN{RCu@Yo!q>!FgP+=QvFKB61uCAoWQ7(z7eL>PlVEPuL$v+@<8Nqw5nqgy27#;IGN4"
    "C?LvR^VY6;YuCJg*BsC_@831=-}xJ^ES&S=uetvT*CF2iKl~SmborL65&WOG{KFd#?~(_ozq#ZeCcFz*$D#{Ymv|sA&edD_m*^M!"
    "c8ZtcF`0;WvfxBkLqR;=$_Gl|3mU<DdhmDGyn8qA`7aLl>>U5{{=Waf`^&p}$zPuH?uyS>=K>i2hZniJMoZUd>iXQ66(iSCBH^yN"
    "|4Ne5mRa>4-Y&o6Y;&@h-aoBVX`&irjd+y)+1}1_B)n@%iUVBZ5IVWrVeu@XHYd}@r4Dbm_+-4c05qNg9aIFSE-CgS7MuxFcT+H+"
    "-lq?fH(^3mj&pB)#{U-31Zq=%W|QzXc6^{ojsZyy!SjXn@=)-Zfdw!fQUu6lJzWO*wgbwn`)0PXw;PIsR*DsR`jeu`4?3&!gU&kr"
    "Agb8&8p1?Xjg_81AgLTdsg`jpK;Vp*zSIbKGn?||^nNoJIf3g`W@IJ)@lQmavWW|9y#}Tx(`l~aGqmO8I8$PvqRoB8E72_xUVuCU"
    "aD~8lV0$T--^Cef0G@Wwqr=w0NSV`N3&87{ff70pno%)f2V&Mf{T?nYlpas%4vsx8j^LpTKpf%Rr->)@*#_78t=*33)~aqXoHMQg"
    "aV;kVvyFbt&ZvvBiBsN$k8jmdvVmA!?2+S9;8EgH;W5NxgvS^UtUatgoUXA4pnyjWz@>1imJPtE2H;f#aH~NEC^?|yfRY1B4k$UG"
    "2ric4oGrsCTZS{X3@2<^j&C`>;UF=~=^F$ahLU3_I7MO)(Fu8Cm`hfRq2w4!j-kNzp5d&CJpctmDbRX>)(f;=p!GtYN}}}wtrr7X"
    "Paa*;d8ItR!~;;!IxN%d0Vrs_kgWreIN)awKmj5PAhJXUOLVXt$d@G^6&^!8MtF?z5TJ1q!5)Ajx6x7>p@T3wvj?D{gC#mxqJywP"
    "vj?D{gQe^sW*XLL_5hR|P;x-Y0i^(x0#FJ-DFCGalmbu+Kq&x4$h52iCMsZ}0wyY80%tMoF~nnphpZ=BAENpY)rY7)M0K3tu*VRO"
    "5gubaP#uUI0+B-?atK5Yfk+%WW+OB-LPH}oG(tnLnzIMwKN=dLp%EIw!6bVC3K|-rp%EGy$%dpBff*ZN#zvU25oT<J85?27Mwqb?"
    "W^9BR8)3#qn6VLNY=jvbVa7(7u@Po$gc%!Q#zvU25oT<J85?27Mg^e2A81qpN(m?>pp<}80!j%eC7_gmA{3Nt4784c)-ljJ23m1c"
    "#2zpU0j*=8bquuPe3v}{MJmfc>lkRonFM<Pid4^l)-lkE^9%L>6rgnsw2pyRoPMwepa897pmhwi;-rK<00n3r1Fd7A6-OuR0VqK0"
    "7-$^>tvFQ44uO|L;N=i_IRswdWx^gqJVtmx<pf^fk-{E;0=ygoFNeSjoWIxuP=J?1cql*+<q$+U1W^t_ln<n<2K*)<h;j&`9D*n("
    "Ck}G+02HW&5JWk-ccCHas3F}nq?3j`F_I1%(mg{uXGqr!d6p#IGNe<6bjgqo8Fb1deL|#1i1Y`ME)4Q$N_v7wKM?8FAbmhGaygO5"
    "T6jRw1!xGH9Kt4tu#xA>IfP9PVUt7H<PbLUATx(V$RQDONQ4{`K^{)$kO(;>LJo<LLn6qt=^PRvheXIB5pqZbI;4k0$RQDONQ4{`"
    "K^|J?kO(;>LSD+9rrc|ypWxRy_;n6`ozrPQ`U!rWgJ0+1*SYe30u=PKLO(0?Q~3i3C}8k87<>)}pM$~6Bl;W+J_m!(!QgW+_#6yA"
    "2ZPVS;Bzqe91K1OXV1aeb8z+?oIRK4q2TN}IC~Dxo`bXJ(&Yr4JqKsc!P)bXYyl$zXV1aeb8z+?3@`@+%)tP2Fu)uPFb4z7!2okG"
    "z#I%PmkusqfH@do4hEQm0p{{h77Q>41I)*=b<Ddwzy$-$!2olxpd2hH2Mfx<f^zBT1{Rcq1?6BtIap8u9#VjZ6yPBRct`;rQh<jP"
    ";2{NgNHLJrGji*|15h$R$p8gz4p3$bD6<8W*#gR}bRH|9%ob2)3n;S%lv(Lk#vXu@0}2in26AhT&G`V^^8q&K18mU;FsKY*QW;>&"
    "KES4ZfNlGr02KIX3`#&L0i^_#5>QG&DFLMfloC)%K#}e)@EI9YfKmZU1t=AuRDe<eN(CqtpbP<J2q;5983M`>P=<gq1e7753;|^b"
    "C?h}_0m=waMu0K`lo6ne0A&OyBS0Ae${0|_fHDS@F`$eAWeg}|Kp6wd7*NK5atJ7gfN}^Zhk$YjD2IS@2q=eua)=|O0qidzTF4{m"
    "HYlA23-T`l(Lx?cXF=&IC>;f*o1k<OlrDnOK~TB}O6Nf78YmqDrCXqM3Y0E^(jic~14?H==?W+v0i_$DbOMwvfYJd_y8lV%Kk51>"
    "9si`;pLF_@E`QSDPrCa_zd7kOCw=Cm$DH(+liqUDS5A7$Nk2L1?<T$7q_3Owbd&CF(z#8#wn@h}>DI;`fC8e0e>8gl3WzoX(Pki8"
    "I83t#pnzyIL9`VZQU!)ofgx33NEH}T1%_0CAyr^V6&O+lhE#zeRbWUJ7*Yj>RDmH?U`Q1hQU!)ofgx33NEH}T1%_0CAyr^V6&O+l"
    "hE#zeRbWUJ7*Yj>RDmH?U`Q1hQU!)ofgx33NEH}T1%_0CAyr^V6&O+lhE#zeRbWUJ7*Yj>RDmH?U`W+KniyeZ1VgI8kSZ{w3Jj?N"
    "L#n`#Dlnu945<P`s=$ycFr*3$sc}wl5^)N9ioD$)KJaX!Z)xT8R%>S5MMD5hKJ)UK!kXG!S?BCS77p^fUQFxcOMkqEnYpo}MNXaQ"
    "@T>aXx^FMuO>Qo(j^3WWySeb!{pXYP|L{Zj=li4c$;r{lslT?r(&@VolZ#L17dNM$-n^fPQ((M0dUyJNF8DF%#rfp;)5$68-}TMa"
    "(aq$;#iy%N*3);**Xx_3oA=kBF0U?bE{-qG)rZN=(ecp*e}8;>G7%%Y*1l1_qxTHl<iB`X_VvT*)#Pk)eDvw`{PfM_^+b;8#li8>"
    "yW`XIBhgR(=f&Ii?^rqB!t2v_r>xH8=xV}2T%8`jzq-Eo^yd8H`pE93{Sm`Gxj23g)W0}T<KSgaUr(a%6{7Tab{i)8j^43}x<37M"
    "eDUta{d#%y=7?G}zg(QK3at4zV*J;WoA-oXh4!n{>&uI4j@kzQ+|b=%*oNYp0tGrS1sEis2R_otYdL)O<C8WkdUtGu=*VhNujuya"
    "A?{}uJEbKc@6Q6qrX8IEcX9=+JU%v_Bc{W~SLA6SmiXJ*t>X!#Mo<_&Q-ULdC4(n}DT6D6ErTzEF$>`g*$mMP$qc~^xeT!ksSKeE"
    "nGBH(i41`Zc?@w3X$)ZuSqxDONen>@ISerjDGVVD84M8&2@C-Y`3vz2=?mct*$dGN$qT^?xeKuisSBYCnG2B%i3@=Xc?)q1X$xTs"
    "Sqo7MNy`PTHAgqIhsWjde0sm!>VRHGWbr#q{bMlrhtRO`E5ol$z03chod5&Ur|4C|;va*`tz!gp@wp^DSK?B`nAaz>BOW}zv#W^)"
    ";^_8azTlyBTtT^aSLU=+@ZEeDXsF%@u<57P`tTZOaFHUsJI)N}QY|RTmi=+{PIy~wcRt^sY|YPaFQ!kA_0;3&p3*&C8%uJcH4eag"
    "LrW?ZHa^_b`&ulBclDYl*7NvyvQ=X&GGo#47n)CV{qnz$UjEnM<>ANwb>KR0A5TtL_mY8^ao8$`q>O+S^0VeO{*%2J{cY6Bs<diZ"
    "W!B3FE%lmivfBAT)fSoRF3*x$WzCkV;@#@$(Tq_Otz4*zDj;xsO{3FU(`lrmqaL%rW^&TtX*mBr<MTGI1}_I0`%fQh%MhFK@hp2S"
    "=+K7r@HpEb!CkaY`8S@qF%)eO+S|WmWF-FOh9OG(inxEp%UpcNU%WZwBjGW{*HTsc!dB6SF%R`JKQMumEkMc?AXN*HDh0@>1;{7`"
    "$hZZ_I0eXI3y{OK;gsEnQ#!*byAQ_(BH}}uP&~bVVS#2W(E^jVpha-@1mu?8kz2ZbDYxj00`pa_t&Op+WI6@*{_}EqKdTqbrzXZI"
    "`#N82W_LV)sokm?D-|!I#S6Q587*Gg#j9xX$}T>R79ZQiv-nsuHCR0qWKb6yno?76!J#GlItX}E_@!6OjfzEj#lomqc2O7fidA~W"
    "%BVO@uQ)XIko1ZpqvANd;@F(W4$4%+Wl%Niq~sY@J5WJpl0nvCI<wN!*E&?KES0ST*_vo7I#eyJsvXc&m}n}yD9L84!wyx4X4O%L"
    "sw0b<2AwF;s$6xcT$z=tE-hCBr`z57-Bh2i*Jt(9{l>pzI}ss*nQFP3FDDC;{EWw8yqZ05<#jXD-ktL>yxQL%gvmy};9(U1s@Gq&"
    "@7L3>vxi!H!NZ467X11ekMSwO!*Wv(+u{BF;^2;lL8L&VH<N22H@u<bDOB}=H*7UUBQ=AEHsONnl@VUp6Gzxc+Cp!6Jv{=vCt@ju"
    "eUy<RW$Z`omlh{gOY6hqJX0EpzyB82w1Qj47&@ln9~s5;SdF`nj0hBjxHatk)$Ge`CAKlQbx&dP`A)_NsOk;f-4aZ{CGQ^+O1J@*"
    "9o#LNT(CwU=2-M`absD-pwsu1R1C?JW~ZWW%LDOkg9x|?uONby8tSK!6v-;-kN+!5U0jL_ggip47ETs#ZHPFWbW78FyZlvs>nko_"
    "+ohchB6dvmP^J-IGNeF8rjeT!<a)`WM9RxW90=K;l5$fYJSO(lkIP>10}@pxr|OKa`wy`koh~M?k4|o4h)iTzfv#u$b$#y>;o`>f"
    "g!ma4%APldtbp0^v>2vXQ&F&$#**!rwlzH|kQ|5$E-=l{IDwuV3Lj?852B|`DOo=~1SyuwT_1By$%PaW`F6s1o3NeKMs|?=mc$C4"
    "YvHD{a8Fqt*Uv7mQ7Qp(qzPHfZ|_ACwpeApD&<;(b2fiC3#L}%HS_`w1Z`%Tfc4gNy>#ZQ$=ej0s@vIyt@YVDmV&D1R7{Uf&VYDg"
    "BMO5v=eau->r}yUoIG+Wp?o~Y(6`MkB?~q)$Z`9wlf9@(GT$M?d%P&E5=@~V^#U9P{*Ps3Z*u;4GC!#dO(azqqF1<&{2<Y3y&8CG"
    "naF+PPrMh#TVe&mU1D*4RcxIEFg{Y7nWhc5OD!66mpTp$_l;hYMY_m+<w<=ePBbMWe&=PgcDmEYFNSEBCyr)T)5m`~W%v=MF7vI<"
    "y<>Y9Q&c{Wt~NU>yO^;9a|Wfy`3tEuGPkP=2N+K8>I)ti4lC%2&|^P<K#F*t9@dkr7I|Uq46ztDqSl3yVG7EXk?mSCz|GcE9-+#Y"
    "cUZP1v`gq#Ziob<*%Xy1S-(oLmUNLr`w}lv(V@{4*ZJ2cazM{aS2MkSJdQxmPTuGSm4-@>mk*EkGv4KzA<&7yWF||Vt<9OOtbWw@"
    "JeWkZ$oh$)o;Sgm)#`D%qD8K`Oz6cusVEC;Bm8et`^7JN6^6$LqnKwKx<iZlV(-t+Z1Rv@Gww=uD<p_1OLWWZ10ve_Qd|a7-o4sB"
    "+nE9Hh=;>m3t3i6Q)c9Q_M#Yg!RU+Af#F}K{vwn+TG&I4BKX2R8!Y3D+~@dnqWKw_Vg0aXu`h#mvLNv#@d^=P=BoR4QE#*$o8qp0"
    "NDEoN0%b!xO0ppP$kz(>W|DA-X#8{7bw1M0Z&ESpr)fq>^W|+Y11G%wnw8?~fbN0kxa3**{n)mwe=P14A#28-l$F4E%11BdSi#uL"
    "OuZstn;x$%6vxd<j?8uqX065*#;bVx3yZs@{=Qx;rpv|w%hf;~fQ}`|bm=|tyZN#Tr8>6N<0!k4m5n^XDgg39I3TiKLBw@#B0L*7"
    "YWnooeEnE&Xxx?yfMG;s+VIuve)gRQon3oND#o$qH0j$ZsnEg)u^8L#y4H#v1Y&IaY2fqm%CiB{6~d;7Cowk0vs&KOD%j<1y$)_r"
    "zSrMp_kl$=H!~Zzo6Wv$PL^xJwC16zmoe{4d9F|y!?mw^_%DDMM7JW-p*PXFM365>?XKEf!U4g)4-mi0^<{R&S@e52*4^LXhLywD"
    "lnwqP7O11^ce6W@ao!XW_}F~&=&wAnyv`o(_=ldT1TG^}X-n&{wWUf4TinDAgBf4j6LQ-XXWmnzGHR^QTw_~x)<9ViKU{Unukgr("
    "w;I5Jca#{1W6E?b*s|?^J*`2joLYQ}g)r%6PUhXCDcS4%G-|-TxV&D}RE0MZG8wz=n5QT<PGoj#ExERq@0!2HaiKMUrq+aMgKJM!"
    "ekvoX8jAQ!S5vH2*6o0h5fbf&dr6~QnvqFVXiyvxh1%K;nF#m1g1hYAJ1+D;EBI%u;O!UURZ~>6K75LN&VpI&`4Wr((LX=$73xo&"
    "{%Y5aWU5lOKb0j>8{50D&KHKI88-&p${Re>?bx5OA9xR?U4iwVw3*&LeQ@3w$2A(YavJPJOCpxG4l%IK?Q-oW9PvY)xH-e46xbbz"
    "`B<o6&t~Z7?r7iU6ee|KFC9~jJ-a*W<z0zk1%t12cMDL$J)2kA%iHDdB=8tP6xmMQTppnuA3iB2&g7`awPjWlDEftIX(tqk-Jr*2"
    "$T9Xi`XF!Rbs2KP(#7Gu?a9O7HoAg&Lfo8rx_fszVUBFvJ$_$n*}+@eW~>)dWn7<m!}djPT+0K!!)xP$eqgC2jKSx0qx-M<l__Pi"
    "@E9<NRB<Qc2h!`-<RlL&KWX-!*oBf-;>s-IlE8MJqx&}+wCK$EXi}MIV?@~$3iY?Ef1{m{&6}l7@AS9LZDUQ2`T+=>>phM+f-tb;"
    "5}yKAm2KI8Jd4F>2@v0E3>hSTVe#?oedT{=VMP1=UqvM8sU1BFAk8z5pOwoqXto*MMASdS#MT%*S{9W^5fm;d&l*C=8(;@x5BXfC"
    "Q!_UWS^-!9bq|%5=Yyrc>vg4f%*uFWX|Ep|diVQH>XW>VvvQnF@^x3Il)S0`U9XSspYEP!^OW*$8N*<p)5;2)c5<iXz0I~_Zx}0C"
    "3($<4B=tjJ7U}QeCTe3U{Fm{znvOq6Zjk(y$&SrzJ!@Pdd^SeIU&8VWF-&3N<e%%Ll&v_B#8~fwcy;>iY5q8Kn{F<bm{(0q1HS1*"
    "?KeI2?XGSa3dnUle3U_s;m^uVTtmKpg@q<y@Mi-0nE-x~mM>Wmfz@L)+3@hJUZ)Myb>tur(^YSbo8LnBQ5{dhwhL>$`su6i2u-ob"
    "iHj^0*~@aXorne!AVyID%-T{l?{HVrG-UyahR!F-HL7JCfN|vHwcqlo5!>ZocYc1Epb!@7b<Olu<XAO!nyMVtw0j=jNDa%!hgrZp"
    "YWhSIhFWYEob4GVi@-f7)~=Z&*J%2JCpFiJ*zQZ3A9rG(zdf<OdM+O1o`d<<^(wY=7wiB1V!mk{u-f&a=#3F&*LJE2G{kQAEuWaA"
    "TA%PpMQb=0O48te?|!FOy3P_fVVp8sH1BP!zVmgcw!!Pz7FobCbvf3X5A((J>0XImty>1Z0GHgV1Js@3dM!*3)-@yhomTvFy|Dd<"
    "b)(Lm=I<!u*BSfXmAF%J{FP6Dhr&Ku<BA6lKw{apUG^^LnjIw}b)WRDiQ%^DY_cO4WQ4}$y{g$oqf>J3ZoWW_4hNIsTY_y*+*R|H"
    "D{^b>4XJBJ(pTFr!LAnNhSS-0V*h2Uro3$c_LuKuR&F;I4|cGHH|NM7CL%e8t|AX?qPd!V@k*_sZJ1T^`|N2ULYLcdwu*r#L_>d0"
    "u7-Kiyj}N$yvHqJX`cjm`WfKB!2FH4pP}E?@UCgwjH#^JKBXsA+`6LSKPr5+Ta*g{D10SG1qLCp?*#Qg)Q?5*d)GDJ?#e&#&2C}{"
    "jCn27L^ydP42SdCl#RJ=G(JqX^R|N~l_hFYIxQtdw@BA+w9;Q{#u%<<w@<>@#1<p#f!XWAQqE#W13yqA2>aI+<CXO?VkkLjjAxp`"
    "ticokpac=R59YvX?5v*BO(XHkJZR)g*U`ewBJZyg<Vpi4TI_69FTS+~38{4<rJaEdQUlyX=N!7OmwE4<ne@(syE2eY7mZe}3oLs+"
    "3?x|^Jrji`Mxzs%yYP3Ci$O{asJ45PbiWi;>!%}O3k?;p&r_tqQ9o|=(%WCl1rL*QJOBQN?0#3Wdu&cH=D}cqZ6V&C?YUbZWK;GG"
    "LpHf5LFz~#yh5+*+dm@Vw_TevoWSxq_8!XyIk;x~d9|ziV<*)x*|ODi8dl8{#JSwTyQx8HVwk==>r!0I-D_<{flPL3GrVqFV*>g%"
    "Yjm4n?dj^&y{Pjha8UWu15v*b=Q)&gk0ZrN8o6V2zn+0e@^9KsVg2FOBazq<(8~zw-Z(-V2Y>!=PDuEsgn7&u_!z0LA8C3&c}^bf"
    "MG^Hw-`mPq$Kwyb>_XRGdOq-Z+uI^f<x<$u_wlYhqVmgVAC(v6AkaZd_OR=01!G`2mlJo7g4OwS-&+h+Y9ZH8#9lIwX4Kf*&9uJ!"
    "8`6f~I`Z8~{8<xDSF{;-@@=$fOf=*d(|=SrrxPg={Pz^Y?%ud6Ye#Dnh;5F5HTN#V7rQ+$VMs1TJ(7OZ_^mrhK_t*^Bab)LZs^dx"
    "#XBSg(w)xR)=xavfQ&|9bC744M99H_8JyYa#?OvzVd>!CHbNON5UlNI>|ni4=#F3_l$PrfeTM4QgNnqXZ+MD0c-O=1rs2DZ$!i}1"
    "n+}w79z>_VYzN5x5LrNH^M}9{T)r)Cru^4B!lNmYC<;!I*cv28Dlw+B!M(e3tevCic(Xr?hx+dvMx|lK#0UM?h0^2jKKe7bg*4Vc"
    "FEo9w|Bi%2kJXp?XNqqj7Ss-1ae>9cOL)4me0W-foXk3RLj#7bwSGfd`|9lu0{@)qadbin7s9q3t4AiZV9-QgN0fuH!-iQ6tpj>k"
    "J+}k)4LDCEuRtX`GRGg)C8)ZP-6<UtRHG$=bBg=Eb-<CNu12HSy?QoT1V~tQ(B0hr1>%y4?4(;q7qpZX+iO1*<?s2RHYwp#Tn*~x"
    "^wdFNN}2Yp^^+75f#<83>2AP%^Ae&BH%#60TX?%D^6_|pT9Pv(CSXetzUPCYW-r<r7@+4gY|qOjFzIg2mJC2T3I22@&?5^lkM2p%"
    ">lsaV(1QI5SDmYE`Zs^=Yg`6$tEvzFdThd0JZQSNS>t20T_a*csC5g4jaIY+0#)XWWyt*OF%UXE&<u-S%c!sWxCU7_m%tEg-_KBH"
    "xKyw_5jP9w%kVN6H|Z5{@?J4tX3pKLbz??1_}i-{bjpKX2pTxgF#oZ+TO?!jpU9*Do}0>SO`o$pqMam4f7g;&Ec30|xIN%|QnZfL"
    "j9v*D9#b-ZQ4CkUKRQ`XpJYIY^t1GB;`p_T&cRNh1l2$y0-4`}oBem)67*2q>Dw3p>879Y*0}Ta?P~UAwi0sJD|U4urvWx&9oY#f"
    "%pO>;x@KX=X8V8Ad^d-m<o)j}m4dv0*MxhCiNfY;Oj*?IF<Z9gDS1yFTF65-tDiQ9HdKcjxSTmDR&>X&^&=x1d4?tf&D=-KrTqH1"
    "p1{QLQ!+pHdSyH9I^YgBA3NP-{Q0i?zMJ9~TameRE&3^h-j)(EDQ}`_tm0;oj%&u7xd~`t>!E%OpAhkyn%`C+2b96|pB^Y@k^E`+"
    "65l?NX^wsygWJ@M&8{W&Ykyi&#p*jr7VEXnaPI5H@`ityJ#BpHn|#^EoMc93Y-0Y|SbE+BNFFlYs4P_LBfhbiFIQpBbvj=?t?mpv"
    "LFpQ%%u;Ts_tmVPtX4c-)@=(US<Dko*V^Ywmu&>qiA9;<C61WRejh7!%cDRCN)}cKEHj=@r08~HF_6deS78^fBW8a*L&6U8ipE1U"
    "fmLWFCJ*%;9j|&``y$T&@I~~^Vmc8>|8$GCt)u$kF;2{E(r2Pn)EveNY2NVuLJJ-*G2YgODZJmA1`t2=-(r0&ybjOFS4=i+BmZT&"
    "2$jw<Q}=tQ=l6l4L%WxLvy0PLt=!3SE$u7oG`mkUrMj6Mk%zNvB2=tnjxzOh`LMjzjbgW&OgvIwjY?gO@F8<pulUiUJMc_<cE(`y"
    "*7QjyESb1S!IWp<{vDHG$htuivOz<HpV4=f4xD^G?<IX6j!E4Vckb(bWV=(FLb=B_BB=Pzlm~7Qrl!ssJFaNtV!Z`ngfnh%dZL>3"
    "G3Tivs`r;AajR+mqm%s6Nq!-nr04KNzJQ27k{N8ZWcSBG{@64A*fajvGk%smW1qZ@^zlBJ8>ijVP5oG#)p&k&{?>%nhgQ5FW;b1a"
    "o~?M$$y0HL&;&F1%w8O{s;&VJ1m>u10$aQ$r;FLzziITkpY*TF#{=}*TD(UgH^IpQwvr!G&)pWhRtIoB|6xO0d}DvDc$8y(6$M<T"
    "150VEq*UJ{F<r%K`);1G(%<&t(j8g+j!+<l)5Ubg7^ik}i}%;H9i~9!#?f78C|{1{GGpHOiujptdcxa&lg<A|2=}M4l(`9w`vHER"
    "-^fh1PPH49&Ch4_<;H`_Jl${Vqb8M;FBE4g@8(CH4>KK@^6;}>>uP!ZbUVA4K0Ve`EzFJk)>1~yRzi#USPrnkLh~jV7%_IQug7S3"
    "PCl5{Ol0Py(e0VQ*@`xFCyVcImb<c%`7$)mLcfTt%vO$SK+&X6uYI~e$jd@+!vw3_$K76bOE{zB!=&}l!c9L;pvh!i6;4p~$^354"
    "bMU|u>Uw?$-zbw=+|C|Yt9+=8naXrsA}V==2v77nav!9>iX8Z9enLH|f1!!~=&{l9VY&HpJ(qtC>XNruWb}2ihX&&GH`(hVsgGWG"
    "odZ*Akmp}&dHCH23J<!TRv9zhM8)3=wdiyZA(swUtdgij1>CoD0IK(w%hgG}spGxUvIw}@37oMKdFc(Vm?YBOfY+M+2<0v0dTbBN"
    "O+8<~UOlz<nip-dFRH>Z`r61yKazrz>ktX2Hv;edXmNYZ&pyw2#B?|fyMy<XA?k#G@!Ge!0zS{@-=5~TX&6008|g!JdK{~9kDjDq"
    "#_u(TAz73Z9uQGeQU#MIii(|hVrmT{sMPX;oMMIJ#N_2^ifZ)uPA0u1BblhiZYY&@Zqw@-_)BT;qm_2Ollb5&>-JIIlCo-DU%o`h"
    "LR>0%e8~uDqddTy=l}?{#kr_+wPmhepg^Fu2wKavS31A{N-snt+xhJisb5Z2Ly@=Cf48)8eWiK9&GD+Zy`u>AB`m4!%l1CGED+4C"
    "WCqS+X;OOf2saP*W8qGAPI7D!_WhEfp<NZhF40%cci%rP3hm<YU+27aV|QX?$ngZD4SLX6M$>eyIlK+?p<t0Vv{?XjN~e5QBR7^l"
    "&OwnEDP~iUmy+8HPU{tSkauh$zV|-8a)(6IDS@*+vb|#j6oa8fWQMT0!vCnbqwA*Q>$Vkbm~JS2Oh@!<CL?ohrPauI=?&)7P7*3)"
    "v0L`58~<*D;KgZR{Y4$9srF98oM%^X-x|u#^q!%3x(uIMQjwZ5w)J#=t1b{)uP?Y(WBc-{6J~r2WK(NkQMt4Rlqu%q!e;i(Dd#vu"
    "g|IKTBqTOETsjSRF%2bKyWRe3s>*IMzLCq?d02|PZ#@bP5!lwg;3+c6D`a}JDn)e1K%d1VwpDY_H4N#Y=Tr<yk0!xYJk5t^muo}~"
    "cazc^62?lA<Vi!BZe-e3aA@@EUkAytdpbpd*t-G!hdK-x*YgY)qlmTZWZA`NOLkXfSPxeYnBRR%@vr6jkyDF)i7%$8P9!HzQdmvR"
    "nyQ91Y!Q>`>29{N7rT`vY8&Nt2SsSVn!>k@bUHUYqQYK4N*2mnp#B3?RZ2N3#L5}b2?9X_8$F8+e=}Rp)+b7!*Xx*boD}-Ularq0"
    "er%7>5OT0jd&>uE2g?-nY<SHi-*|C-PsFt_r0EWZxUny&Hr{`+`1rb~jdf)$4nXr;aqG8+*4O>zNGv@z*JOT@Tw1K&2pbngEx4^)"
    "bhp<%8d(Hq;e@U+8vHr%$r?5gOHi3{69%pJ3EN3F9&68F=VsL)N4JDlq`~;1aUz>n-1O*nKBcTlsW*6x<sHB4v<2TZ*p%MApTMPb"
    "bGy!2jOakW8<XjxPPedb;#bmA9(5ZMRAj3i&dXi>BifvN2A%fHu1R3;E=>xhRzxEwkd#)ydu(9~4x>YX&3SxF6oBBy*@}p-01V?$"
    "LL5~r#T##Ri|Ufh7LI#{Wy5HWC@xp?1y3M%?>SKL2$7i0g3@30V68~lOih27ID6bllKHS`@R+b!KER3w+uPX_<(Mh*j)kjZ!1vKN"
    "yq|Ata$UweJbUjpBP5CQ_?_>;64b#E)zN4aV6b5pWRh*70X4>leoN!gZ_eko<V<Os=MMa<%hj7_Yfwn!smW)`VMh8t#`e(37e`O+"
    "(2GgpYBrTocH2!8Y$5xmbYuta``1j5+0SFXnXjT9N$@M_>~Ngor{s;GNbA8Wt7pq;$&~Yx(-iqb-v9Eshj0^nv)3F%Zqk}xJqJ-+"
    "p6<bx>E@qTIw8}wu5-p9GX;q+?+AGDa$h%%e|}7rJ(z)axyid#5FOLn>ASeQ?V9C~MOUA7+Ap<M>=08joPO|pj}>`;ZLE!vb?HR;"
    "dnY(4pRMY}x5nKpaE*nnhu{feANROzlXE{XBRQx0(99?%W2*#CJ1p8FmUBA~(qh-EblZXTWreu+#=SQ~?64u#mpt?aw@A`<+!M~E"
    "zUQhs19LOu?qqM5_p@NxHZA+3$>BY7yQtsXT*Ok4{LFd#dGj&oFdu_$=fk)np_{G~ud<O(z8@tW*Qn>-g?C?(wrk>k<Gh&dEKWiP"
    "cn8-F+iB-*y5tvAmyFyENxS<=_pIH`qwPHY_=OKD!PlN4!h+{ug9EcX=8rGW5{5$;`Z`_)3?p2>G3dkj=Xx;>`^VOIV)>f}kb!xh"
    "y7nH2eDns?U&l9gTWo;+sq1v?r0pmB&dapY%?lo_fv-CM4TXVyJwS-KfMV=(xM-z|ZmMJ#!`(B}CX*6XC8(U{jl)it4O8z8p03#r"
    "V6ogyV@=BEGO|j7L#{(HKwi4`g+?ZZ5)3+<+U5#-TF-CHOTb-f>2{T*3WU%ub<}<Na2*?KxV3q?T(w%<JZLkkbw%Gcwdrzn=Zb{R"
    "ZR%=wxZCPF_m6Ef$K<DIQC!vSbTz%H*71INQ!(Mrxl>2OXqRef7vkMZ$^5>rtm6?Sl;ld@OHR7net&M=C~u?tF8AA;TAePrgO~E_"
    "P)8z@?`+lazPlR?VT;@AyiL7UV!y5U2punGH-QhjRn+Nl%e&x-RsBR6!0%QRY2JnJdKJFw@R2Jz?J9hS<2Lu+_K$J`?&6Fff^ZoY"
    "W`CaE#aFkO58n40S;?=PQyT}`ZxE|Wgqsbh{iSO^KYie4=xAV8)75y+!@WE*a;(44!d|wNCV~vgp|G8+rCq|xTJ@wrFucA$Gi!gA"
    "ZUp#x{QBbBlktjogKwE4d-&DTE>IZ-o(O>KgLQe_syuR#OkK#Mn6OJYn4kiFOlV($i8fzppA*)f!-MB^c+i{*`K`Y3jjHe3%*|}|"
    "FkdWhm?#Obz!bM?vNv|T+3u;v5G!;r3%g?<cGd2r>y~1dSYuR3bY0n=Tde3?Umy*+DL+T~ym#@}QwWv4AO8O864#p7pCfUtIsG{j"
    "*TF>35;xK3@sA+=VW;q62|D=E67+Wyg{EB79X#dW|G0Vnar4}hn`ht0axI>oy}D(-uqU83a(Fkt%+`~wpC(m!+I#V9;PdH^iIt8H"
    "qcmTVgC-N}G%{aFPM{x~>~%lNp_3d&n80Ehq&L@v5oM(*7m5kWP^A?j>}juzu!}^RdX?Y-JRb^JzE#{Cl`K%U2}@?-_6x&9{cd)*"
    "oX(ftv<1W;rIWay_6=-#97(h+hVt7)uc1Zl_M~tR2|mZN%?NX`?ApaxuXgFqWqrFMTKGO&tu1)ma<LF*SF110helag5;tzjzVZmC"
    "*=H<nDHW%@lh#Yqt%ANuH?}~6j~OE*HutBi)zX`m$@NXSazLwW)7mF5@6&p9rQd(ChohFa!8f%d0k%OTHvl`Nx%#3@GpVTQ;#c#M"
    "(_Z`2?HHM2RW-v1?`h5P7H_M#;=5i(0;l(k{65d`r4-n8=2jw$iUpKcnCY)%u9d*Fu}{bKVmiC8n;>?c*KQ>vM@v&lf9=75k2>(h"
    "WnLQHoGhnLcJTP!u%;mDz1N$`tl%?>+cZj+vzqVOYUTK%$i*ryvpy_dNUX25w!oZH+Fi91?<#QChvA&>hjcBx_^rjF*8jC#Fa+k("
    "af%9l^Z)?tXm9|dq`7BgDide)ZAAY;ma}faTZE3w#^R;h-)Te2P9%s>@-2@8oJQ)1jV<2B<{QIyS4!eU%@*J11|<vR*e{8!XOD9x"
    "yM!twl#zP<RY=O!d~t_G@HhMO;MIQu7jn4@CJX<EHU0F!-((C#e(>?{kNP#<x68$xO>x~?@5KSXn)zPU7ZxdR`FxON{A`K+C<geE"
    "6<IalKk_OYRPskgZ_2U!F;<`GM=s0cnff6=<?2&TZwh)-(3?`eDX7sxb%SbUR4b!enX1+FkUmxF69J@dWEGVeQa4nsA^jLp;Ss$V"
    "Q(@JyL-m8o3<~-&q{8acp?pJ)W?bjRk1>5x$jsy$>P9|Nqfli^`Z1Da#tJ{O8%2Y$A^o6k$Qfi<De1>p{*WDGKZf#$L>>D<g>x!g"
    "P~n0KmsGf<!X*{1sBlGvhg5h-g@;slBnwxPB#I&ZIF!>}9MYQ+y&2<2aaaOTY_{=+{V3^8CEoxb8%(Z#h>?mP^hV&2l~shTW{2j2"
    "b(MxQrs0ffIAa>lA<;%o^Ip=Ail&?BCnwU%iL?r$`9jfrNob*N4CQpQAM}RiVyFsN^roUWGzBHqDhW=R(Hp{ZNt95Q>WBIye^f*D"
    "Lzbzit%_Q&s8&UADr&u=)++^&8m*{56-{?FQa^|isH<aYVoU(Xxq73@s85Q16a&EwX2b@wT>dCC^+R@}BsN$Q8!U-ymBh75;#xzE"
    "#Z{74OCs8aL=~x1E!ox(46P6yq94?jfWufgE!ZJ-b(pE@s+Q=_q4=L6D;^+d{)mh}BIA$9_zgvdT=HNPVif#GCRvAEm28>I2d#Fw"
    "%=oe&80(+?$mvaPaRkLZi%gD5{x!(xhk8@ckCJ{+Rk<|Sj}iSC(~m>>gJv_!2r|)RmJ#HPAd?))h+MObAZG+QBgjO_G>HXG2m3*g"
    "iO7lbupb0DC&)zqSx%5iFlB_DOyQ>>$OS<rnMDhe{UFE%L6%Fk*w;cW2DU;lwAR@$Q(B3HJF?_*v+j)L$9i9?AB2vQ&`}aPh(Qq7"
    "W<LlWC82|ON26O*E`J$VjHYS;()3U*T5Rk`ZgHioqK;M6F_PRFF|4c_SuCtkUouC<$sILFDMq8pQl}IvtlD{^)a7(8Cm(}KXKfn$"
    "%d_SU{m6+kDkufLDd<h<=bnsT03fGj`cY<*dy-P)@YjNVl=P#b9}P1mC<<JbsZUfrvl(_Nf0Rw5vKu9}E>%1>b(zlFc?tEQDXRE?"
    "B|lMbKyC$T9R+DYY`Sy#5FdDR@`qH9N<v8~m?{0Jgn$v9sz8-YPGewV{^)xq-{kU#)a}J5Dw7-1iv1YN>O(3s1oL593nqhs1MeC#"
    "mLSTEN;$Wq;SgvYjdKk4Fsm9)epX0?yry+?M(gHGm7#TWMhp6E{AZ`5b~?RpaQfWWD4W$%gpE`8?2Wy|L;dgb+2U^V_288-S<&9&"
    "NSdzx;$hR+|F3j#>)HKRBOYEDX0E{$dWO(3gnl6eq8O&oDTF>DWTVg{pabz5LQD$1LFf!wGcp`;C$$}b#Qx!J3yni)8_+Z$V+4=p"
    "|A@&Em=()GECsO)4h7>B%ZUFY7E~#i2>*u{79v-OSD_CGX(}YCkfK5a3epjhQ%FrA1clrKOA!o(7Zx-kXu9HGhnZOP{2%^R2ph2m"
    "hWzV@e-+|pR0y8H{}D`qe;xC$WBzr_zY1+v>?p>E8glui8hJ^E(pjuhjHE`*oB89ick)mzH3=6c5B$g^Zi^Kt=lJ7TQb1<Y<(<Et"
    "AVH(9s>9Du<}v%PTbH*>^@T@;QSY(daKk*q$^X4LfBWHNa{2K;*^BD$1FFGqw~6xr?&OwYdG@r*@2Q<~^La{5qn4S-IkBb+_LVmO"
    "9A!K52x{34AKp4ihi+x_Fg}6uA7-1HQO0`Kj-|2Dq@KOYU$q&f#kx9kt%hM)+(_`7Fk9hJh9h5>5kTGBZ=(sSx>(*m-7nMEs);M%"
    "D0fzWUa@%z&TIolRWtkr6DHFNP3$Kii(D&>ND0p4ay`dk;unz+F#xGY>X)8f!Bto4f_}pOIN~lPe;r+);2{M6(FA`@PDKGx?wYrD"
    "&0D+X{k!IXu6h5idH>GeaAo0~7k|zDPq+^8_W$9(IHb$BT#exWyyYL>aCnzIn*Gfs|1jZQxH=YHxVppxNp!B>%D+Uv*tb)>6pzV7"
    "ypshdvKk8F@m4-i0$<Pw-qVA>yXM`ydCz}wxM%11m-qMm2i{-a)l2^JoOf4zzB(7c_&>bJ)iqkWMpM`4#;h2LkrD}a&HY!Bl(x*O"
    "_waW49cP=9#q|DZok|ncAZx^<^w0KomLuU^Q&Jq@8i&xy-42Uq3AH(yHZFB|yTvEtwFRK@6zHHLFm*|>AF<#}n7W&S0rft8n7j!S"
    "s&brr>ofkhfF@9z`ZJq^x3S{`O>zuKatNL;te1y^&kQVp>5w8oF6-$s$hRF(X5BZlmA&0i9JErb(9@q3O@7c>ogZ}8=?788p4Sj2"
    "s%otC`~gYj2uii|WB~$ay!53;z?<2WFQ@mLxkw;fr!pfeOOSse@{~<nVCyw7HJMIx6`!FkC&!r*0~KxVBVLJaiSPpC8GtJU#sk|+"
    "x%@89Py_I^dmbIO4n}^R4qE_T&kU5%fzXVK2|Ez8_UZR<X`%FZN_TMVad89>WdPy`=RQq5`_DGG)^F{0M7LITi{YGc4Tx(wA((CS"
    "V|GSeluexSCf0nbmXZy`;$n{+j{=Vpj|z_=9wR))cwp^e_2G1lJpctfY5*>UQ?+aWPBj3p8h~33GC;`zB?puoP;x-Y0Yz}J4Ciba"
    "PT4Y?v1K@6%W{0n@eK!wSx(;|*f5kFL%}H$dx%cR6T@7xS_~z}P;v|fw)YHYP3!?E7)pWG3$$LK^#ZLI@>CM77ihg0$a?bVlFlpT"
    "`6V8Jg4SV~W)DC?>xFC`h{ORudjJX$SpbnGI#{BE<v_kH@u=_^;xWQwjE4Y?lL+<z6uFI-(g+=d(V0B}1syEW!4e&W6`DN&1syD9"
    "2QkyIMzaT?<baX`N)9LmpcH^o07?NU1)vmwQUFQ;C_<)X6);f&6BRH~0TVcjVUHmmBRph1(fSb8hp0Y8^&zU`1cyC_c#QBE<ALfx"
    "<PeA)0+B-?atK7?&@mgKp%EGyp`j5Pg4LWoApg<O2n~(U5Dq5U15nV=2n~(U&`35UwFu1E2s1XqjEyj3Bh1(cGd9AEjWA;)%-9Gs"
    "Ho}aJFk>Uk*a$N=!i<eDV<XJi2s1XqjEyj3Bh1(cGd3y!1^z&z5>QG&DFLMfloC)%Kq&#G1Qem5WMiOp4784c)-lkEqayZzSqNwy"
    "1Fd7A73aI`0Vq;g23p5JE6ya?15l)T2DFZWR-9k32cQ70W1w{mwBq!GJpcu09RsanpcN-2>;Wi1>lkPq1FbkZVGlq7TE{@^7-+?z"
    "N_Ggm90D(gz{?@<0xuKx7~(O)11cx*0*@5-02JWm5O_HRUf}%29)JS89Ku5Zf+&X|${~ny2%>x-T{Yl00YQ{Q5akd=IXQ8Vn+Kpk"
    "ErcM-$-N5=Nk<LorXig)<cX1V(2(vK(m6xAX2`Q7>6Rg#GNem}bjYAnCg~F*Jwl{Eh;(6)M^n-hMEZe9uLkJ@l99`aJl4VkiY`Dy"
    "*yIp4IfRWoU(O+HatNCo!X}5Xkq4PMBti~}kV7KmkO=Z{I)_BaArW#&gd7q<o=xYF2stD|4vCOMBG4f{Bti~}kV7KmkO=b7I)_Ba"
    "ArbOY?lk3I6a56g&cUy9@avpT`_WJE>m2+#2fxmh_Y<I?pB4I9p`XehKtKV5&%xkxF!&q{ULMisVDLE@d=3VmgTd!u@HrTK4hElt"
    "!RKJ`IXHU`&Ypv_=iuzQJP!qD&%xPqaP}OWJ(n&g;Osd#dk)T?k7NrN5jcAe&Ypv_=U{+27+?+tn1cc4V1PLoU=9YDg8}AXfVp&V"
    "0Rzmz0CO<F91Jj*hq7RRIT&C*maSvn<pC}jU=9YDg9YVaK{;4Z4i=P4M>nvb94sgY3(CQQ3h<BuJfr{*DZoPt@Q?yLqyP^oz(b0G"
    "te%lu2OfZu0ZIlaaC3k%TR@pDpv)FfW~K930cEy;GFw2IEuhRww=(tslpIiSurQEYb8OBB*q#rtK_6g?K7c`G0F%l9TlN7q?E`Gv"
    "2L+(OPh(I5N(m?>pp<}80!j%eC7_gmQUZ!}cY)8ypaPT%P%1#F0Hp$y3Q#IQsQ_gNC__LQ0?H6jhJZ2zlp&xD0c8j%LqHh;$_P+K"
    "fHDG<5ul6!WdtZAKp6qb2vEj=G6s|}po{@!3@Bqj83W1~P{x2V29!fUIRunLKsf}ILqItMltVx{1e8M@Aq`-E0ntJpNw-1iG+2;-"
    "5r`J@NIDBjS3&70DBT35lc01Fln#Q@Jy1FaO4mT?7%1HWrBk4E36u_j(j8Db14>sw=?Ey@0HqV4bODqOfYSX>I{!)6Kk4`<-TtK0"
    "pLF??4u8_!Px{SCuQ};6Cq3q*znt`zlfH7&Q%?HHNq;x#?IwNQq^Fy7Z<Ee#(zQ)Gwn?`(_5c(RE&QX|15iM;8HhFm(ZXSxJpctn"
    "n}KLE5G`D(*#l5Ov>Avt1JT0CnmqsoM4N$VGY~D@uh|1oK(rZ%HUrVZDV;q41w@;HXfqHkT(;Q*P(ZX9h&BV!!kL>r00l&wNum{="
    "wrrmXzc0`(RGb1Tj`Y$j$mI;Q3l&E?ZWd5+3i3Gv?Lx&VpyCwRau?+82HM4zyTF#4Jpe`B0Fb^|($7vh#To8+fCAcuUnqM3igbjN"
    "_E6An4%*E@yW|H4+Jz@*0l!c70F;tk@T6BA9)JScg{M7x019XqZky}@D3#%)2ina+yE$kVUiH!ilRW?hw3~x=;Z4aNfCAdhLA&s)"
    "EZ}a>9)JScg{vid019X~2kpZ9l05(gv<uIC=>pCkfCAdhLA&q@XAeLD?dG6eIEoi=$7c^f0qw$foIL;qw3~x=bI>ll%Gm=@K)X3;"
    "HwW$Jpxqp_TYz?<Ll@AY3+T`VbZF@pTtJ5|phFkXp$q8Hh4g%c!KQ%0rh)=eK>?|tfK*UGDkvZo6p#uENCgF?f&x-O0jZ#XR09b!"
    "1C$I<;KB$6q=EucK>?|tfK*UGDkvZo6p#uENCgF?f&x-O0jZ#XR8T-FC?FLSkO~S&1qGyn0#ZQ%si1&VP(UguAQcpl3JORC1*C!k"
    "Qb7T!pnz0RKq@F86%>#P3P=S7q#DR01sp0s0jZ#XR8T-FC?FLSkO~S&1qGyn0#ZQ%si1&VP(UguAdNGUlciVKPh~WZu!BPrZBHwo"
    "x1L_aU9tqw<TGxc>AR`Dl{MZzROKMg>&3KAzU0emm}y-*THw_QE)UJ&t^4-k-Q?!t>get1yPFGt-G4qwe=k3Tf4)CDpPU?>oce3~"
    "E1kakFuC}2esOd9>CO9z@cO{3qj#tO=YqRET%1piKb@Si{$1Z(9o<YmTztAZWj%e@e7(Lox_N*7>GJC0=HmF`Tz#0_933BB@b|~3"
    "ClfKUYwa7=J9^K+P5z6QWnVv>UQNy>$48$|&rjb>UQgthUK|`By*oZVKN9`qe_p(O|BjX8ExbN`cgpHaj;<yg#MSBX`>X4VPjAjI"
    "u8-_q+8;68lZ)f`K>dpYH4a|(^z|hAULi_<XSZRZ@8}(ysO!^D#~1Hz+^?5MZ;q%%^UK8vtH7FnBgTI{xp`0MRcOCDy}rD-=BRD("
    "&kwd54BJqAQ=mWxrT~NF^T0<sc`b*}etgnqMemM{5FJ?!>J{BSJ;eP=V_q2q<o#K|O`@X{@J_D3mB**fbEJIO_=Y_##1elyyLCMO"
    ")Cda0M^bQPuw?LLFlBIMux0RNFlHf~A)6tZA(<hVA(tVRA(bJNA(J7JA(0`FA&()BA&nu7A&Vi3A&DV~A%`J`A%!7?A%h`;A%P))"
    "A%7u$A$=iyA$uWuA$cKqA$K8mA$1{iA#)*eA#ovaA#WjWA#EXSA!{LOA!)gwwdUw%_VBnoo=@+WTRG&&2uyw_$$tz6{}7rTer5QT"
    "sdu^hRs2Kq{Q%5Q(M!UtLgm&m!Z`Vy5uZ1islm+ali3kZp3&LWOapOr`!HYdP+G3w-1}9AG%uLle3xjb-U!g?UMu?Wn#&-cPuGuI"
    ";LLC?*McH#*&kOAg}3E){y7cG*4%&NV*2!0Pdyi1Qo5&WXGu=<h67A*Xi23)HL*ti?LJ&4Z)el{S}d`5^_r*Z^mvW4b!aSGV;S=o"
    "+AWFt<$oW&{I9{w!;k;#z`YJ~JUL-)Cj&3zuvJuA8B;HGbA#9TPxfN;w^1vr(yC>ZSuY>7)N8uQYUcx0TjajHJZq_~s^)*A2l?Os"
    "pX^GeK;5mL9?dvd(Lofdq6#|RUeg#x)(itFFKG<yubG@icr(wx&-hG^tHH}b#{Sbs-(}FM-sM@#3}xEr9v){K<kO7SDV=6S(9C8$"
    "+S|WmAU6KxhT%;6iZG+a%UpcNU%WY_KjJA2)>2da!j{;E@hbH)KQMumEkMc?AXN*HDh0@>1;{7`$hZZ_I0eXI3y{OK;gsEnQ#!*b"
    "yAQ_(BEr#{P&~bVVS#4+(gKsWphXCh1mu?8kz2ZbDYxj00`pa_t&Op+WcC*J{_}EqKdTqbrzWH^`#N82W_LVYvfZj0D-|!I#S6Q5"
    "87*Gg#j9xX$}T>R79ZQiv-nsuHCR3JY*6(Znj%$j!J#D>J4k<1GNxC|jfzEj#lomqcF`sDidA~W%BVO@uQ)W7l=O-tqvANd;@F(W"
    "4w_cOWl%NiqyZXLJ5WJpl0nvCI<wMJ<~mfZEPbv6*_vo7I#eyJsvXc&m}n}yXwYV>!wyx4X4O%Lsw0b<2AwF;s$6xcT$z=tE-hCB"
    "r`z57-Bh2i*Jt(9{l>pVI}s7dnQFP3FDDC;YmtY2y_!96<#jXD-ktNP-`d|Fgq=vf;89!us@Gq&@7L3>vxi!H!J`#V7W}p>4=F67"
    "QFHqe+y4Fi;^2-)U8T6jH<N22H@ulEC^G(mH%dMQKQ?0(H_^%Kl@ZO{6SmyQ5k+r#Jw4%sCqObqnU#TQWvE&0mll>;%Ob|Z%B!q3"
    "deq+ky(<b5qX6sC`Q3oHZin3zXdgYnwR`D(ddTix1~K(tA?;@(0@qVpLM-<=ISt%CCnq5^dM|@e;l_LEd^mV{FP-(J8R!e?2`LnM"
    "L%1H7yEnWW8DE?*;d{fsY^CpMFh=8h-^+knBINfns2!v5_cG4geGTq5ZA9uz-?OIMIs2Zi4k-$H8J3p4p!Z<~U`JAq^gUBf%7(tD"
    "t9wp}eun5Gub+{1N))r7*;27P_A^%<l8E#=RXq<YIe$<;GMKxpm<fA&8HNXLG$%?=Dzqo5QBSIbH(ipREy()RZ9waYdM7gT^rqL@"
    "d9?Pd&+Vo2KP|slKa(0wtg~m{XeV;~!7Q>*^*#jLo5ZV^;g~6ldKm;jUKp9boXki)+7}wIeQ&X}^kqHgLtD2cMC)f+DkH3p86@Q-"
    ">#Sw0MF;-=`|tlB^LIXF"
)
_XSD_CACHE = None


def _xsd():
    global _XSD_CACHE
    if _XSD_CACHE is None:
        _XSD_CACHE = json.loads(zlib.decompress(
            base64.b85decode(_XSD_B85.encode())).decode())
    return _XSD_CACHE


def _modelo_do_tipo(dados, tipo):
    """Modelo de conteúdo de um tipo: lista do XSD, ['ct', modelo],
    ['ext', base, modelo] (base + acréscimo) ou ['simple', base]."""
    if tipo is None:
        return None
    if isinstance(tipo, list):
        if tipo and tipo[0] == "ct":
            return _modelo_do_tipo(dados, tipo[1])
        if tipo and tipo[0] == "ext":
            base = _modelo_do_tipo(dados, dados["c"].get(tipo[1]))
            acrescimo = _modelo_do_tipo(dados, tipo[2]) if len(tipo) > 2 else None
            partes = [p for p in (base, acrescimo) if p]
            if not partes:
                return None
            return partes[0] if len(partes) == 1 else ["s", 1, 1, partes]
        if tipo and tipo[0] == "simple":
            return tipo
        return tipo  # já é um modelo (sequence/choice/element)
    if tipo in dados["c"]:
        return _modelo_do_tipo(dados, dados["c"][tipo])
    return None


def _facetas_do_tipo(dados, tipo, profundidade=0):
    """(base_primitiva, [facetas...]) de um tipo simples, seguindo a
    cadeia de restrições. Enumeração vem em facetas['enum']."""
    if profundidade > 10 or tipo is None:
        return None, []
    if isinstance(tipo, list):
        if tipo and tipo[0] == "st":
            base, facetas = tipo[1]
            primitiva, outras = _facetas_do_tipo(dados, base, profundidade + 1)
            return primitiva or base, [facetas] + outras
        if tipo and tipo[0] == "simple":
            return _facetas_do_tipo(dados, tipo[1], profundidade + 1)
        return None, []
    if tipo in dados["s"]:
        base, facetas = dados["s"][tipo]
        primitiva, outras = _facetas_do_tipo(dados, base, profundidade + 1)
        return primitiva or base, [facetas] + outras
    if tipo in dados["c"]:
        modelo = dados["c"][tipo]
        if isinstance(modelo, list) and modelo and modelo[0] == "simple":
            return _facetas_do_tipo(dados, modelo[1], profundidade + 1)
        return None, []
    return tipo, []  # primitivo do XML Schema (string, date, decimal...)


class _NFA:
    """Autômato do modelo de conteúdo (sequence/choice/repetições)."""

    def __init__(self):
        self.eps = {}    # estado -> {estados}
        self.trans = {}  # estado -> [(nome|None=any, tipo, destino)]
        self.n = 0

    def novo(self):
        self.n += 1
        return self.n

    def ligar_eps(self, a, b):
        self.eps.setdefault(a, set()).add(b)

    def fragmento(self, modelo):
        """Retorna (início, fim) do fragmento do modelo."""
        ini, fim = self.novo(), self.novo()
        if modelo is None:
            self.ligar_eps(ini, fim)
            return ini, fim
        tag = modelo[0]
        if tag == "e":
            _, nome, tipo, mn, mx = modelo
            self._repetir(ini, fim, mn, mx,
                          lambda: self._elemento(nome, tipo))
        elif tag == "a":
            _, mn, mx = modelo
            self._repetir(ini, fim, mn, mx, lambda: self._elemento(None, None))
        elif tag in ("s", "c"):
            _, mn, mx, filhos = modelo

            def montar(filhos=filhos, tag=tag):
                a, b = self.novo(), self.novo()
                if tag == "c":
                    for filho in filhos:
                        fi, ff = self.fragmento(filho)
                        self.ligar_eps(a, fi)
                        self.ligar_eps(ff, b)
                    if not filhos:
                        self.ligar_eps(a, b)
                else:
                    atual = a
                    for filho in filhos:
                        fi, ff = self.fragmento(filho)
                        self.ligar_eps(atual, fi)
                        atual = ff
                    self.ligar_eps(atual, b)
                return a, b
            self._repetir(ini, fim, mn, mx, montar)
        else:
            self.ligar_eps(ini, fim)
        return ini, fim

    def _elemento(self, nome, tipo):
        a, b = self.novo(), self.novo()
        self.trans.setdefault(a, []).append((nome, tipo, b))
        return a, b

    def _repetir(self, ini, fim, mn, mx, montar):
        if mx == 0:
            self.ligar_eps(ini, fim)
            return
        atual = ini
        obrigatorias = max(mn, 0)
        for _ in range(obrigatorias):
            fi, ff = montar()
            self.ligar_eps(atual, fi)
            atual = ff
        if mx == -1:  # unbounded: laço opcional
            fi, ff = montar()
            self.ligar_eps(atual, fi)
            self.ligar_eps(atual, fim)
            self.ligar_eps(ff, fi)
            self.ligar_eps(ff, fim)
        else:
            for _ in range(mx - obrigatorias):
                fi, ff = montar()
                self.ligar_eps(atual, fim)
                self.ligar_eps(atual, fi)
                atual = ff
            self.ligar_eps(atual, fim)

    def fecho(self, estados):
        pilha = list(estados)
        vistos = set(pilha)
        while pilha:
            e = pilha.pop()
            for d in self.eps.get(e, ()):
                if d not in vistos:
                    vistos.add(d)
                    pilha.append(d)
        return vistos

    def esperados(self, estados):
        """[(nome, tipo)] que podem vir agora a partir destes estados."""
        saida, vistos = [], set()
        for e in estados:
            for nome, tipo, _d in self.trans.get(e, ()):
                if nome and nome not in vistos:
                    vistos.add(nome)
                    saida.append((nome, tipo))
        return saida


def _casar_filhos(modelo, nomes):
    """Casa os filhos (nomes) com o modelo maximizando os casados e
    minimizando erros, com recuperação como a do validador concorrente:
    filho que não cabe é inesperado; elemento obrigatório do modelo que
    não veio é faltante (e o casamento continua depois dele, sem
    transformar todos os seguintes em erro).

    Retorna (casados: {índice: tipo}, inesperados: [(índice, esperados)],
    faltantes: [(nome, tipo, índice_do_filho_seguinte)], esperados_fim).
    """
    nfa = _NFA()
    ini, fim = nfa.fragmento(modelo)
    # dp[i]: {estado: ((casados, -erros), anterior)} após i filhos.
    # anterior: (i_anterior, estado_anterior, tipo_passo, info)
    # tipo_passo: 'casou' (info=tipo), 'inesperado', 'faltante'
    # (info=(nome, tipo)) — faltante não consome filho (mesma camada).
    def fechar_camada(camada, i):
        # expande faltantes (pular elemento do modelo) até estabilizar
        mudou = True
        while mudou:
            mudou = False
            for estado, (pontos, _ant) in list(camada.items()):
                for rotulo, tipo, destino in nfa.trans.get(estado, ()):
                    if rotulo is None:
                        continue
                    novo_pontos = (pontos[0], pontos[1] - 1)
                    for d in nfa.fecho({destino}):
                        if camada.get(d, ((-1, -999),))[0] < novo_pontos:
                            camada[d] = (novo_pontos,
                                         (i, estado, "faltante", (rotulo, tipo)))
                            mudou = True
        return camada

    dp = [fechar_camada({e: ((0, 0), None) for e in nfa.fecho({ini})}, 0)]
    for i, nome in enumerate(nomes):
        atual = {}
        for estado, (pontos, _ant) in dp[i].items():
            # pular o filho (inesperado)
            novo_pontos = (pontos[0], pontos[1] - 1)
            if atual.get(estado, ((-1, -999),))[0] < novo_pontos:
                atual[estado] = (novo_pontos, (i, estado, "inesperado", None))
            for rotulo, tipo, destino in nfa.trans.get(estado, ()):
                if rotulo is None or rotulo == nome:
                    novo_pontos = (pontos[0] + 1, pontos[1])
                    for d in nfa.fecho({destino}):
                        if atual.get(d, ((-1, -999),))[0] < novo_pontos:
                            atual[d] = (novo_pontos, (i, estado, "casou", tipo))
        dp.append(fechar_camada(atual, i + 1))
    # melhor estado final: aceita > mais casados > menos erros
    melhor, melhor_chave = None, None
    for estado, (pontos, _ant) in dp[-1].items():
        chave = (1 if fim in nfa.fecho({estado}) else 0, pontos)
        if melhor_chave is None or chave > melhor_chave:
            melhor, melhor_chave = estado, chave
    casados, inesperados, faltantes = {}, [], []
    i, estado = len(nomes), melhor
    while i > 0 or (dp[i][estado][1] is not None):
        _pontos, anterior = dp[i][estado]
        if anterior is None:
            break
        i_ant, estado_ant, passo, info = anterior
        if passo == "casou":
            casados[i - 1] = info
        elif passo == "inesperado":
            melhores = [e for e, (p, _a) in dp[i - 1].items()
                        if p == max(p2 for p2, _a2 in dp[i - 1].values())]
            inesperados.append((i - 1, nfa.esperados(nfa.fecho(melhores))))
        elif passo == "faltante":
            faltantes.append((info[0], info[1], i))
        i, estado = i_ant, estado_ant
    inesperados.reverse()
    faltantes.reverse()
    esperados_fim = []
    if fim not in nfa.fecho({melhor}):
        for nome_f, tipo_f in _caminho_para_aceitar(nfa, melhor, fim):
            faltantes.append((nome_f, tipo_f, len(nomes)))
    if faltantes:
        # esperado no ponto do primeiro faltante (inclui o opcional que
        # vem antes do obrigatório, ex.: motivoEncerramento, regime)
        i0 = faltantes[0][2]
        melhores = [e for e, (p, _a) in dp[i0].items()
                    if p == max(p2 for p2, _a2 in dp[i0].values())]
        esperados_fim = nfa.esperados(nfa.fecho(melhores))
    return casados, inesperados, faltantes, esperados_fim


def _caminho_para_aceitar(nfa, origem, fim):
    """Menor sequência de elementos obrigatórios de origem até aceitar."""
    from collections import deque
    fila = deque()
    for e in nfa.fecho({origem}):
        fila.append((e, []))
    vistos = {e for e, _ in fila}
    while fila:
        estado, caminho = fila.popleft()
        if estado == fim:
            return caminho
        for rotulo, tipo, destino in nfa.trans.get(estado, ()):
            for d in nfa.fecho({destino}):
                if d not in vistos:
                    vistos.add(d)
                    fila.append((d, caminho + [(rotulo, tipo)] if rotulo
                                 else caminho))
    return []


def _nomes_do_modelo(modelo, saida=None):
    saida = set() if saida is None else saida
    if isinstance(modelo, list):
        if modelo and modelo[0] == "e":
            saida.add(modelo[1])
        for item in modelo:
            if isinstance(item, list):
                _nomes_do_modelo(item, saida)
    return saida


def _obrigatoriedade_modelo(modelo, saida=None, pai_obrigatorio=True):
    """{nome: True/False} — o campo é obrigatório neste bloco, segundo o
    esquema oficial da versão? Obrigatório só se ele e todos os grupos
    acima dele exigem pelo menos uma ocorrência. Em grupo de escolha
    (choice), cada alternativa sozinha é opcional. Se o mesmo nome
    aparece obrigatório num lugar e opcional noutro, vale opcional
    (nunca afirmar obrigatório sem certeza)."""
    saida = {} if saida is None else saida
    if not isinstance(modelo, list) or not modelo:
        return saida
    tag = modelo[0]
    if tag == "e":
        _t, nome, _tipo, mn, _mx = modelo
        obrigatorio = bool(pai_obrigatorio and mn and mn > 0)
        if nome in saida:
            saida[nome] = saida[nome] and obrigatorio
        else:
            saida[nome] = obrigatorio
    elif tag in ("s", "c"):
        _t, mn, _mx, filhos = modelo
        # sequence opcional (mn=0) torna os filhos opcionais; choice:
        # uma alternativa basta, nenhuma sozinha é obrigatória
        filhos_obrigatorios = bool(pai_obrigatorio and mn and mn > 0
                                   and tag == "s")
        for filho in filhos:
            _obrigatoriedade_modelo(filho, saida, filhos_obrigatorios)
    return saida


def _rotular_esperados(nomes, obrigatoriedade):
    """'tipoIdent (opcional), regimeAtendimento (obrigatório)' — para
    ninguém confundir campo esperado com campo obrigatório."""
    return ", ".join(
        f"{n} ({'obrigatório' if obrigatoriedade.get(n) else 'opcional'})"
        for n in nomes)


def _ordem_no_modelo(modelo, nome, contador=None):
    """Posição (ordem de leitura) do elemento no modelo, p/ inserir certo."""
    if contador is None:
        contador = [0]
    if isinstance(modelo, list):
        if modelo and modelo[0] == "e":
            contador[0] += 1
            if modelo[1] == nome:
                return contador[0]
        for item in modelo:
            if isinstance(item, list):
                achou = _ordem_no_modelo(item, nome, contador)
                if achou is not None:
                    return achou
    return None


def _acao_estrutural(**kw):
    return "estrutural:" + json.dumps(kw, ensure_ascii=False)


def _valor_padrao(campo, indice_no_pai):
    if campo == "sequencialItem":
        return str(indice_no_pai + 1)
    return "PREENCHER"


def _validar_simples(dados, campo, tipo, valor):
    """Crítica de enumeração/formato do tipo simples, ou None.
    Retorna (mensagem, valores_validos|None, correcao|None)."""
    if not valor or valor == "PREENCHER":
        return None
    primitiva, facetas = _facetas_do_tipo(dados, tipo)
    enum = None
    for f in facetas:
        if f.get("enum"):
            enum = f["enum"]
            break
    if enum is not None and valor not in enum:
        # formato inequívoco: mesmo número sem o zero à esquerda
        correcao = None
        if valor.isdigit():
            correcao = next((v for v in enum
                             if v.isdigit() and int(v) == int(valor)), None)
        lista = ", ".join(enum[:20]) + (", ..." if len(enum) > 20 else "")
        if correcao:
            return (f"o valor {valor} viola a enumeração do campo "
                    f"({lista}): falta o zero à esquerda, o esperado é "
                    f"{correcao}.", enum, correcao)
        return (f"o valor {valor} não existe na enumeração do campo "
                f"(valores válidos: {lista}).", enum, None)
    # formatos primitivos
    formatos = {
        "date": (r"\d{4}-\d{2}-\d{2}", "AAAA-MM-DD"),
        "time": (r"\d{2}:\d{2}:\d{2}(\.\d+)?", "HH:MM:SS"),
        "dateTime": (r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}.*", "AAAA-MM-DDTHH:MM:SS"),
        "integer": (r"[+-]?\d+", "número inteiro"),
        "decimal": (r"[+-]?(\d+(\.\d*)?|\.\d+)", "número decimal com ponto"),
        "boolean": (r"true|false|1|0", "true/false"),
    }
    if primitiva in formatos:
        padrao, rotulo = formatos[primitiva]
        if not re.fullmatch(padrao, valor):
            return (f"o valor {valor} não está no formato esperado "
                    f"({rotulo}).", None, None)
    for f in facetas:
        if "pattern" in f:
            try:
                if not re.fullmatch(f["pattern"], valor):
                    return (f"o valor {valor} não segue o padrão do campo "
                            f"({f['pattern']}).", None, None)
            except re.error:
                pass
        for chave, rotulo in (("length", "exatamente"),
                              ("minLength", "no mínimo"),
                              ("maxLength", "no máximo")):
            if chave in f:
                limite = int(f[chave])
                if ((chave == "length" and len(valor) != limite) or
                        (chave == "minLength" and len(valor) < limite) or
                        (chave == "maxLength" and len(valor) > limite)):
                    return (f"o valor {valor} tem {len(valor)} caractere(s); "
                            f"o esperado é {rotulo} {limite}.", None, None)
        if "totalDigits" in f and re.fullmatch(r"[+-]?[\d.]+", valor):
            digitos = len(re.sub(r"\D", "", valor).lstrip("0")) or 1
            if digitos > int(f["totalDigits"]):
                return (f"o valor {valor} tem dígitos demais; o máximo é "
                        f"{f['totalDigits']}.", None, None)
        if "fractionDigits" in f and "." in valor \
                and not campo.startswith("valor"):
            if len(valor.split(".")[1]) > int(f["fractionDigits"]):
                return (f"o valor {valor} tem casas decimais demais; o "
                        f"máximo é {f['fractionDigits']}.", None, None)
        for chave, sinal in (("minInclusive", ">="), ("maxInclusive", "<="),
                             ("minExclusive", ">"), ("maxExclusive", "<")):
            if chave in f:
                try:
                    numero, limite = Decimal(valor), Decimal(f[chave])
                except InvalidOperation:
                    continue
                ok = {">=": numero >= limite, "<=": numero <= limite,
                      ">": numero > limite, "<": numero < limite}[sinal]
                if not ok:
                    return (f"o valor {valor} está fora do intervalo do "
                            f"campo ({sinal} {f[chave]}).", None, None)
    return None


# Campo nao esperado que e nome errado de campo obrigatorio conhecido:
# (pai, campo errado) -> campo correto, que fica como irmao do pai.
# Nesses casos NUNCA oferecer excluir a linha (20/12/2026): a
# linha e necessaria, troca-se a tag pelo campo certo no lugar certo,
# preservando o valor. Excluir so quando nao ha correspondente e o
# campo e realmente descartavel naquela versao.
CORRESPONDENTES_ESTRUTURAIS = {
    ("contratadoSolicitante", "nomeContratado"): "nomeContratadoSolicitante",
    ("contratadoExecutante", "nomeContratado"): "nomeContratadoExecutante",
}


def validar_estrutural(texto, root, versao):
    """Valida a estrutura contra o XSD oficial da versão apresentada.

    Erros: elemento não esperado/fora de sequência, conteúdo incompleto
    (linha faltante) e enumeração/formato de tipo simples — cada um com
    linha, guia, pai, esperado e conserto oferecido no painel."""
    dados = _xsd().get(versao)
    if not dados:
        return []
    problemas = []
    # ocorrência global (documento) e linha de cada elemento
    ocorrencia = {}
    contagem = {}
    for e in root.iter():
        nome = local(e.tag)
        ocorrencia[id(e)] = contagem.get(nome, 0)
        contagem[nome] = contagem.get(nome, 0) + 1
    linhas = {}

    def linha_do(e):
        nome = local(e.tag)
        if nome not in linhas:
            linhas[nome] = [texto.count("\n", 0, m.start()) + 1
                            for m in re.finditer(
                                r"<(?:\w+:)?" + re.escape(nome)
                                + r"(?:\s[^>]*)?>", texto)]
        idx = ocorrencia[id(e)]
        return linhas[nome][idx] if idx < len(linhas[nome]) else None

    pais = {id(f): p for p in root.iter() for f in p}

    def guia_de(e):
        atual = e
        while atual is not None:
            if local(atual.tag) in TIPOS_GUIA:
                numero = texto_de(atual, "numeroGuiaPrestador")
                return f" [Guia: {numero}]" if numero else ""
            atual = pais.get(id(atual))
        return ""

    def visitar(e, tipo, modelo_pai=None):
        nome = local(e.tag)
        modelo = _modelo_do_tipo(dados, tipo)
        filhos = list(e)
        if modelo is None or (isinstance(modelo, list) and modelo
                              and modelo[0] == "simple"):
            # folha: valida o valor pelo tipo simples
            if not filhos and nome not in DOMINIOS:
                valor = (e.text or "").strip()
                critica = _validar_simples(dados, nome, tipo, valor)
                if critica and not (versao.startswith("4.") and valor in
                                    MAPEAMENTOS_CODIGO_4X.get(nome, {})):
                    mensagem, validos, correcao = critica
                    consertos = []
                    if correcao:
                        consertos.append((
                            f"Corrigir para {correcao}",
                            f"preencher_campo:{nome}:{ocorrencia[id(e)]}:{correcao}"))
                    # Hora inválida (ex.: 00:00): oferecer horário
                    # padrão, início 08:00 e fim 09:00 (1h de
                    # diferença); só conserta se aceitar.
                    if nome in ("horaInicial", "horaFinal"):
                        sugerida = ("08:00:00" if nome == "horaInicial"
                                    else "09:00:00")
                        consertos.append((
                            f"Usar {sugerida} "
                            f"({'início 08:00, fim 09:00'})",
                            f"preencher_campo:{nome}:"
                            f"{ocorrencia[id(e)]}:{sugerida}"))
                    problemas.append(problema(
                        "erro",
                        f"[Linha: {linha_do(e)}]{guia_de(e)} O campo {nome}: "
                        + mensagem
                        + (" Escolha o valor certo na tabela ao lado."
                           if validos else ""),
                        consertos[0][1] if consertos else None,
                        consertos[0][0] if consertos else "",
                        nome, linha=linha_do(e), campo=nome,
                        ocorrencia=ocorrencia[id(e)], consertos=consertos,
                        dominio_valores=[(v, "") for v in validos]
                        if validos else None,
                        dominio_titulo=f"Valores válidos de {nome} (XSD {versao})",
                        orientacao="Escolha um valor válido na lista ao lado "
                                   "que o campo é preenchido na linha certa."
                        if validos else
                        "Corrija o valor direto no editor e clique em "
                        "'Recalcular erros'.",
                        explicacao=(
                            f"O campo {nome} é "
                            + ("OBRIGATÓRIO neste bloco"
                               if _obrigatoriedade_modelo(modelo_pai).get(nome)
                               else "OPCIONAL neste bloco — ele poderia "
                                    "nem estar no arquivo; mas, estando "
                                    "presente,")
                            + f" o valor dele precisa ser válido na "
                              f"versão {versao}. "
                            + ("Escolha um valor da lista ao lado que o "
                               "campo é preenchido na linha certa."
                               if validos else
                               "Corrija o valor direto no editor."))))
            return
        nomes = [local(f.tag) for f in filhos]
        casados, inesperados, faltantes, esperados_fim = _casar_filhos(
            modelo, nomes)
        nomes_modelo = _nomes_do_modelo(modelo)
        obrigatoriedade = _obrigatoriedade_modelo(modelo)
        for indice, esperados in inesperados:
            filho = filhos[indice]
            filho_nome = nomes[indice]
            esperados_nomes = [n for n, _t in esperados]
            # faltante obrigatório que este filho "atropelou" (ex.:
            # dataExecucao antes do sequencialItem): oferecer inserir
            atropelados = [(n, t) for n, t in esperados
                           if n not in nomes]
            # Só faltante OBRIGATÓRIO vira conserto de inserir/substituir.
            # Campo opcional esperado (ex.: tipoIdent) não é conserto:
            # oferecer inserir confundia (20/12/2026).
            atropelados_obrigatorios = [
                (n, t) for n, t in atropelados if obrigatoriedade.get(n)]
            fora_de_sequencia_filho = filho_nome in nomes_modelo
            if fora_de_sequencia_filho:
                titulo = (f"O campo '{filho_nome}' está fora da sequência "
                          f"em '{nome}'")
            else:
                titulo = (f"O campo '{filho_nome}' não faz parte de "
                          f"'{nome}' nesta versão")
            esperado_txt = (_rotular_esperados(esperados_nomes,
                                               obrigatoriedade)
                            if esperados_nomes else "nenhum outro campo")
            consertos = []
            # Escolha exclusiva (21/12/2026): em codigoContratado é OU
            # CNPJ OU codigoNaOperadora, nunca os dois. Mensagem diz
            # isso e oferece excluir uma ou outra linha.
            if nome == "codigoContratado" and \
                    "cnpjLocalExecutante" in nomes and \
                    "codigoNaOperadora" in nomes:
                for campo_excluir, rotulo_excluir in (
                        ("cnpjLocalExecutante",
                         "Excluir cnpjLocalExecutante e ficar com "
                         "codigoNaOperadora"),
                        ("codigoNaOperadora",
                         "Excluir codigoNaOperadora e ficar com "
                         "cnpjLocalExecutante")):
                    el_excluir = filhos[nomes.index(campo_excluir)]
                    consertos.append((
                        rotulo_excluir,
                        _acao_estrutural(
                            op="remover", campo=campo_excluir,
                            ocorrencia=ocorrencia[id(el_excluir)])))
                problemas.append(problema(
                    "erro",
                    f"[Linha: {linha_do(filho)}]{guia_de(filho)} "
                    "Em codigoContratado tem que ser OU "
                    "cnpjLocalExecutante OU codigoNaOperadora — os "
                    "dois juntos dão erro. Escolha qual linha excluir "
                    "nos botões ao lado; nada é apagado sem o seu "
                    "clique.",
                    consertos[0][1], consertos[0][0], filho_nome,
                    linha=linha_do(filho), campo=filho_nome,
                    ocorrencia=ocorrencia[id(filho)],
                    consertos=consertos,
                    orientacao="É uma escolha: ou CNPJ ou código na "
                               "operadora. Você decide qual fica.",
                    explicacao="O bloco codigoContratado aceita uma "
                               "identificação só: ou o CNPJ "
                               "(cnpjLocalExecutante) ou o código na "
                               "operadora (codigoNaOperadora). Com as "
                               "duas linhas o arquivo é recusado. "
                               "Exclua a que não deve ir."))
                continue
            correspondente = CORRESPONDENTES_ESTRUTURAIS.get((nome, filho_nome))
            # So troca a tag se o campo correto existe no modelo do avo
            # nesta versao (nomeContratadoSolicitante no SP/SADT 4.x).
            # nomeContratadoExecutante foi retirado na 4.00 e nao existe
            # em dadosExecutante: trocar a tag criaria outro erro, entao
            # ali o conserto e retirar explicando, com o nome preservado
            # em nomeContratadoSolicitante.
            if correspondente and correspondente not in _nomes_do_modelo(
                    modelo_pai):
                correspondente = None
            orientacao_erro = None
            if correspondente:
                avo = pais.get(id(e))
                correta = next((f for f in (list(avo) if avo is not None else [])
                                if local(f.tag) == correspondente), None)
                valor_errado = (filho.text or "").strip()
                if correta is not None:
                    consertos.append((
                        f"Usar '{valor_errado}' em {correspondente} e "
                        f"retirar a linha errada {filho_nome}",
                        _acao_estrutural(
                            op="substituir_valor", campo=filho_nome,
                            ocorrencia=ocorrencia[id(filho)],
                            campo_certo=correspondente,
                            ocorrencia_certa=ocorrencia[id(correta)])))
                    orientacao_erro = (
                        f"A linha {filho_nome} é necessária: o nome certo "
                        f"e {correspondente}, que ja existe com outro "
                        "valor. O conserto coloca o valor da linha errada "
                        "na linha certa e retira a errada, sem duplicar "
                        "nem perder o nome do contratado.")
                else:
                    consertos.append((
                        f"Trocar {filho_nome} por {correspondente} no "
                        "lugar certo (mantém o valor)",
                        _acao_estrutural(
                            op="renomear_mover", campo=filho_nome,
                            ocorrencia=ocorrencia[id(filho)],
                            novo=correspondente, pai_alvo=nome,
                            pai_alvo_ocorrencia=ocorrencia[id(e)])))
                    orientacao_erro = (
                        f"A linha {filho_nome} é necessária e não deve "
                        f"ser excluida: o nome certo é {correspondente}, "
                        f"como irmão de {nome}. O conserto troca a tag e "
                        "move a linha para o lugar certo, mantendo o valor.")
            # substituir pelo campo esperado faltante (preserva o valor
            # quando é texto simples) / inserir o faltante antes dele
            for faltante, _t in ([] if correspondente
                                 else atropelados_obrigatorios[:2]):
                consertos.append((
                    f"Inserir {faltante} antes de {filho_nome}",
                    _acao_estrutural(
                        op="inserir", pai=nome, pai_ocorrencia=ocorrencia[id(e)],
                        campo=faltante,
                        valor=_valor_padrao(faltante, indice),
                        antes_de_indice=indice)))
            if (atropelados_obrigatorios and not list(filho)
                    and not correspondente):
                faltante = atropelados_obrigatorios[0][0]
                consertos.append((
                    f"Substituir {filho_nome} por {faltante} (mantém o valor)",
                    _acao_estrutural(
                        op="renomear", campo=filho_nome,
                        ocorrencia=ocorrencia[id(filho)], novo=faltante)))
            if (filho_nome in [n for n, _t, _i in faltantes]
                    and not correspondente):
                ordem_filho = _ordem_no_modelo(modelo, filho_nome) or 999
                posicao = len(filhos)
                for j, outro in enumerate(nomes):
                    ordem = _ordem_no_modelo(modelo, outro)
                    if ordem is not None and ordem > ordem_filho and j != indice:
                        posicao = j
                        break
                consertos.insert(0, (
                    f"Mover {filho_nome} para a posição certa em {nome}",
                    _acao_estrutural(
                        op="mover", campo=filho_nome,
                        ocorrencia=ocorrencia[id(filho)], pai=nome,
                        pai_ocorrencia=ocorrencia[id(e)],
                        antes_de_indice=posicao, de_indice=indice)))
            if not correspondente and not (
                    fora_de_sequencia_filho
                    and obrigatoriedade.get(filho_nome)):
                # campo obrigatório fora de sequência: só mover, nunca
                # oferecer excluir a linha (20/12/2026)
                rotulo_remover = f"Remover a linha {filho_nome}"
                if (nome, filho_nome) == ("contratadoExecutante",
                                          "nomeContratado"):
                    rotulo_remover = (
                        "Retirar nomeContratado do executante (campo "
                        "retirado na versão 4; o nome fica em "
                        "nomeContratadoSolicitante)")
                    orientacao_erro = (
                        "Em dadosExecutante não existe campo de nome "
                        "nesta versao (nomeContratadoExecutante foi "
                        "retirado na 4.00): trocar a tag criaria outro "
                        "erro. O nome do contratado fica preservado em "
                        "nomeContratadoSolicitante; aqui a linha sai.")
                consertos.append((
                    rotulo_remover,
                    _acao_estrutural(op="remover", campo=filho_nome,
                                     ocorrencia=ocorrencia[id(filho)])))
            # Explicação em linguagem simples (20/12/2026):
            # obrigatório ou opcional, por que deu erro, o que cada
            # conserto faz — sem termo técnico cru na tela.
            if filho_nome == "nomeBeneficiario" and versao.startswith("4."):
                _ti = dados["s"].get("dm_tipoIdent") or [None, {}]
                codigos_ident = _ti[1].get("enum") or []
                explicacao_erro = (
                    "Na versão 4 o campo nomeBeneficiario foi RETIRADO: "
                    "ele não existe mais dentro de dadosBeneficiario, "
                    "por isso deu erro. Os campos que podem vir neste "
                    "lugar são tipoIdent e identificadorBeneficiario, "
                    "mas os dois são OPCIONAIS no esquema oficial — "
                    "não precisa inserir nenhum dos dois. O conserto "
                    "certo é só remover a linha nomeBeneficiario. "
                    "(Se um dia o tipoIdent estiver no arquivo, o valor "
                    "dele tem que ser um código válido da tabela dele"
                    + (f", de {codigos_ident[0]} a {codigos_ident[-1]}"
                       if codigos_ident else "")
                    + ".)")
            elif correspondente:
                explicacao_erro = (
                    f"O nome do contratado é OBRIGATÓRIO, mas a tag "
                    f"certa nesta versão é {correspondente}, não "
                    f"{filho_nome} dentro de {nome}. " + (orientacao_erro or ""))
            elif fora_de_sequencia_filho:
                explicacao_erro = (
                    f"O campo {filho_nome} existe nesta versão e é "
                    + ("OBRIGATÓRIO" if obrigatoriedade.get(filho_nome)
                       else "OPCIONAL")
                    + f" em {nome}; o erro é só a posição: ele está fora "
                      "da ordem que o esquema oficial manda. O conserto "
                      "'Mover' coloca a linha na posição certa mantendo "
                      "o valor. "
                    + ("Não ofereço remover: campo obrigatório não se "
                       "exclui, só se coloca no lugar certo."
                       if obrigatoriedade.get(filho_nome) else
                       "Remover também resolve, porque o campo é opcional."))
            else:
                faltam_obrig = [n for n, _t in atropelados_obrigatorios]
                opcionais_esperados = [n for n in esperados_nomes
                                       if not obrigatoriedade.get(n)
                                       and n not in nomes]
                explicacao_erro = (
                    f"O campo {filho_nome} não existe dentro de {nome} "
                    f"na versão {versao} (foi retirado ou nunca fez "
                    "parte deste bloco), por isso deu erro. Neste ponto "
                    f"o esquema oficial espera: {esperado_txt}. "
                    + (f"Falta campo OBRIGATÓRIO: "
                       f"{', '.join(faltam_obrig)} — o conserto insere "
                       "a linha no lugar certo para preencher, ou "
                       "substitui a linha errada por ela mantendo o "
                       "valor. " if faltam_obrig else "")
                    + (f"{', '.join(opcionais_esperados)} é opcional: "
                       "não precisa inserir. " if opcionais_esperados
                       else "")
                    + f"'Remover a linha {filho_nome}' apaga só esta "
                      "linha errada. Nada é apagado sem o seu clique.")
                if orientacao_erro:
                    explicacao_erro += " " + orientacao_erro
            problemas.append(problema(
                "erro",
                f"[Linha: {linha_do(filho)}]{guia_de(filho)} {titulo} "
                f"(versão {versao}). Esperado neste ponto: {esperado_txt}. "
                "Escolha o conserto no painel ao lado — nada é apagado "
                "sem o seu clique.",
                consertos[0][1], consertos[0][0], filho_nome,
                linha=linha_do(filho), campo=filho_nome,
                ocorrencia=ocorrencia[id(filho)], consertos=consertos,
                orientacao=orientacao_erro or
                "Use os botões ao lado: cada um diz o que faz. "
                "Você decide.",
                explicacao=explicacao_erro))
        # conteúdo incompleto (faltante obrigatório)
        fora_de_sequencia = {nomes[i] for i, _e in inesperados}
        faltantes = [(n, t, i) for n, t, i in faltantes
                     if n not in ("hash", "Padrao", "versaoPadrao")
                     and n not in fora_de_sequencia]
        if faltantes:
            esperados_nomes = [n for n, _t in esperados_fim]
            faltantes_nomes = [n for n, _t, _i in faltantes]
            primeiro, primeiro_tipo, indice_seguinte = faltantes[0]
            seguinte = (nomes[indice_seguinte]
                        if indice_seguinte < len(nomes) else None)
            # posição de inserção: antes do primeiro filho que vem depois
            # do faltante na ordem do modelo; senão no fim do pai
            ordem_faltante = _ordem_no_modelo(modelo, primeiro) or 999
            posicao = len(filhos)
            for i, filho_nome in enumerate(nomes):
                ordem = _ordem_no_modelo(modelo, filho_nome)
                if ordem is not None and ordem > ordem_faltante:
                    posicao = i
                    break
            # domínio do primeiro faltante (lista pesquisável no painel)
            dominio_valores, dominio_titulo = None, ""
            if primeiro in DOMINIOS:
                dominio_valores = list(DOMINIOS[primeiro]["valores"].items())
                dominio_titulo = DOMINIOS[primeiro]["tabela"]
            else:
                _prim, facetas = _facetas_do_tipo(dados, primeiro_tipo)
                enum = next((f["enum"] for f in facetas if f.get("enum")),
                            None)
                if enum:
                    dominio_valores = [(v, "") for v in enum]
                    dominio_titulo = (f"Valores válidos de {primeiro} "
                                      f"(XSD {versao})")
            # opcionais esperados antes do obrigatório (ex.:
            # motivoEncerramento antes de regimeAtendimento) também são
            # oferecidos para inserir, como no concorrente
            opcionais_antes = [n for n in esperados_nomes
                               if n not in faltantes_nomes
                               and n not in nomes]
            valor_inserir = _valor_padrao(primeiro, posicao)
            if primeiro == "sequencialItem":
                avo = pais.get(id(e))
                irmaos = list(avo) if avo is not None else [e]
                valor_inserir = str(irmaos.index(e) + 1)
            consertos = [(
                f"Inserir {primeiro} para preencher",
                _acao_estrutural(
                    op="inserir", pai=nome, pai_ocorrencia=ocorrencia[id(e)],
                    campo=primeiro, valor=valor_inserir,
                    antes_de_indice=posicao))]
            for opcional in opcionais_antes[:2]:
                ordem_op = _ordem_no_modelo(modelo, opcional) or 999
                pos_op = len(filhos)
                for i, filho_nome in enumerate(nomes):
                    ordem = _ordem_no_modelo(modelo, filho_nome)
                    if ordem is not None and ordem > ordem_op:
                        pos_op = i
                        break
                consertos.append((
                    f"Inserir também {opcional} (opcional)",
                    _acao_estrutural(
                        op="inserir", pai=nome,
                        pai_ocorrencia=ocorrencia[id(e)], campo=opcional,
                        valor="PREENCHER", antes_de_indice=pos_op)))
            problemas.append(problema(
                "erro",
                f"[Linha: {linha_do(e)}]{guia_de(e)} De acordo com o XSD "
                f"{versao}, o conteúdo do elemento '{nome}' está incompleto: "
                f"falta {', '.join(faltantes_nomes)} (obrigatório)"
                + (f" antes de '{seguinte}'" if seguinte else "")
                + f". Esperado neste ponto: "
                f"{_rotular_esperados(esperados_nomes, obrigatoriedade) if esperados_nomes else ', '.join(faltantes_nomes)}. "
                + ("Escolha o valor na tabela ao lado que a linha é "
                   "inserida já preenchida no lugar certo."
                   if dominio_valores else
                   "O botão ao lado insere a linha faltante no lugar certo "
                   "para preencher."),
                consertos[0][1], consertos[0][0], nome,
                linha=linha_do(e), campo=primeiro,
                ocorrencia=None, consertos=consertos,
                dominio_valores=dominio_valores,
                dominio_titulo=dominio_titulo,
                dominio_acao=_acao_estrutural(
                    op="inserir", pai=nome, pai_ocorrencia=ocorrencia[id(e)],
                    campo=primeiro, valor="{valor}",
                    antes_de_indice=posicao),
                orientacao="Escolha o valor na lista (pesquise por código "
                           "ou descrição): a linha é inserida no lugar "
                           "certo já preenchida."
                if dominio_valores else
                "Clique em 'Corrigir selecionado': a linha faltante é "
                "inserida no lugar certo com PREENCHER para digitar.",
                explicacao=(
                    f"Falta {', '.join(faltantes_nomes)} dentro de "
                    f"{nome}, e esse campo é OBRIGATÓRIO na versão "
                    f"{versao}: sem ele o arquivo é recusado. "
                    + (f"Neste ponto também poderia vir "
                       f"{', '.join(opcionais_antes)}, mas é OPCIONAL — "
                       "não precisa inserir; o botão dele vem marcado "
                       "(opcional) só para quem quiser. "
                       if opcionais_antes else "")
                    + ("Escolha o valor na tabela ao lado que a linha "
                       "obrigatória é inserida já preenchida no lugar "
                       "certo; 'Preencher para todos' faz o mesmo em "
                       "todas as guias com o mesmo problema."
                       if dominio_valores else
                       "O botão 'Inserir' cria a linha obrigatória no "
                       "lugar certo, com PREENCHER para você digitar "
                       "o valor."))))
        for indice, filho in enumerate(filhos):
            if indice in casados:
                visitar(filho, casados[indice], modelo)

    tipo_raiz = dados["g"].get(local(root.tag))
    if tipo_raiz is None:
        problemas.append(problema(
            "erro",
            f"O elemento raiz '{local(root.tag)}' não é esperado na versão "
            f"{versao}; o esperado é 'mensagemTISS'.",
            None, "", local(root.tag), linha=linha_do(root),
            orientacao="Confira se este é um arquivo TISS de lote de guias."))
        return problemas
    visitar(root, tipo_raiz)
    return problemas


def _span_elemento(texto, campo, ocorrencia):
    """(início, fim, início_interno, fim_interno) da ocorrência do
    elemento no texto, contando aninhamento do mesmo nome."""
    padrao = re.compile(r"<(/?)((?:\w+:)?" + re.escape(campo)
                        + r")((?:\s[^>]*?)?)(/?)>")
    profundidade, inicio, inicio_interno = 0, None, None
    vistas = -1
    for m in padrao.finditer(texto):
        fecha, _nome, _attrs, auto = m.groups()
        if not fecha and not auto:
            if profundidade == 0:
                vistas += 1
                if vistas == ocorrencia:
                    inicio, inicio_interno = m.start(), m.end()
            profundidade += 1
        elif auto and profundidade == 0:
            vistas += 1
            if vistas == ocorrencia:
                return m.start(), m.end(), m.end(), m.end()
        elif fecha:
            profundidade -= 1
            if profundidade == 0 and inicio is not None:
                return inicio, m.end(), inicio_interno, m.start()
    return None


def _filhos_spans(texto, inicio_interno, fim_interno):
    """Spans dos elementos filhos diretos dentro do intervalo."""
    padrao = re.compile(r"<(/?)((?:\w+:)?[\w.-]+)((?:\s[^>]*?)?)(/?)>")
    filhos, profundidade, inicio = [], 0, None
    for m in padrao.finditer(texto, inicio_interno, fim_interno):
        fecha, _nome, _attrs, auto = m.groups()
        if not fecha and not auto:
            if profundidade == 0:
                inicio = m.start()
            profundidade += 1
        elif auto and profundidade == 0:
            filhos.append((m.start(), m.end()))
        elif fecha:
            profundidade -= 1
            if profundidade == 0 and inicio is not None:
                filhos.append((inicio, m.end()))
                inicio = None
    return filhos


def _aplicar_estrutural(texto, dados_acao):
    """Aplica conserto estrutural escolhido: remover / renomear /
    inserir linha no lugar certo. Hash recalculado por último."""
    p = prefixo(texto)
    op = dados_acao.get("op")
    if op == "remover":
        campo, ocorrencia = dados_acao["campo"], dados_acao["ocorrencia"]
        span = _span_elemento(texto, campo, ocorrencia)
        if not span:
            return texto, f"Campo {campo} não encontrado (já removido?)."
        inicio, fim = span[0], span[1]
        # leva a indentação e a quebra de linha da própria linha
        ini_linha = texto.rfind("\n", 0, inicio) + 1
        if texto[ini_linha:inicio].strip() == "":
            inicio = ini_linha
        if texto[fim:fim + 1] == "\n":
            fim += 1
        novo = texto[:inicio] + texto[fim:]
        novo, h = _recalcular_hash_texto(novo)
        return novo, (f"Linha {campo} removida. Hash recalculado: {h}")
    if op == "renomear":
        campo, ocorrencia, novo_nome = (dados_acao["campo"],
                                        dados_acao["ocorrencia"],
                                        dados_acao["novo"])
        span = _span_elemento(texto, campo, ocorrencia)
        if not span:
            return texto, f"Campo {campo} não encontrado (já corrigido?)."
        trecho = texto[span[0]:span[1]]
        trecho = re.sub(r"<((?:\w+:)?)" + re.escape(campo) + r"(\s[^>]*)?(/?)>",
                        r"<\1" + novo_nome + r"\2\3>", trecho, count=1)
        trecho = re.sub(r"</((?:\w+:)?)" + re.escape(campo) + r">",
                        r"</\1" + novo_nome + ">", trecho, count=1)
        novo = texto[:span[0]] + trecho + texto[span[1]:]
        novo, h = _recalcular_hash_texto(novo)
        return novo, (f"{campo} substituído por {novo_nome} (valor "
                      f"mantido). Hash recalculado: {h}")
    if op == "renomear_mover":
        # Troca a tag pelo campo correto e move a linha para logo depois
        # do pai atual (irmao dele), preservando o valor.
        campo, ocorrencia, novo_nome = (dados_acao["campo"],
                                        dados_acao["ocorrencia"],
                                        dados_acao["novo"])
        span = _span_elemento(texto, campo, ocorrencia)
        if not span:
            return texto, f"Campo {campo} não encontrado (já corrigido?)."
        trecho = texto[span[0]:span[1]].strip()
        trecho = re.sub(r"<((?:\w+:)?)" + re.escape(campo) + r"(\s[^>]*)?(/?)>",
                        r"<\1" + novo_nome + r"\2\3>", trecho, count=1)
        trecho = re.sub(r"</((?:\w+:)?)" + re.escape(campo) + r">",
                        r"</\1" + novo_nome + ">", trecho, count=1)
        novo, _msg = _aplicar_estrutural(
            texto, {"op": "remover", "campo": campo,
                    "ocorrencia": ocorrencia})
        pai_span = _span_elemento(novo, dados_acao["pai_alvo"],
                                  dados_acao["pai_alvo_ocorrencia"])
        if not pai_span:
            return texto, "Elemento pai não encontrado; nada alterado."
        ini_linha = novo.rfind("\n", 0, pai_span[0]) + 1
        indentacao = novo[ini_linha:pai_span[0]]
        if indentacao.strip():
            indentacao = "            "
        fim = pai_span[1]
        if novo[fim:fim + 1] == "\n":
            novo = (novo[:fim + 1] + indentacao + trecho + "\n"
                    + novo[fim + 1:])
        else:
            novo = novo[:fim] + "\n" + indentacao + trecho + novo[fim:]
        novo, h = _recalcular_hash_texto(novo)
        return novo, (f"{campo} trocado por {novo_nome} no lugar certo "
                      f"(valor mantido). Hash recalculado: {h}")
    if op == "substituir_valor":
        # Linha correta ja existe: valor da errada vai para ela e a
        # errada sai, sem duplicar nem perder o nome.
        campo, ocorrencia = dados_acao["campo"], dados_acao["ocorrencia"]
        certo, ocorrencia_certa = (dados_acao["campo_certo"],
                                   dados_acao["ocorrencia_certa"])
        span_errado = _span_elemento(texto, campo, ocorrencia)
        span_certo = _span_elemento(texto, certo, ocorrencia_certa)
        if not span_errado or not span_certo:
            return texto, "Linha errada ou correta não encontrada."
        valor = texto[span_errado[2]:span_errado[3]]
        novo = texto[:span_certo[2]] + valor + texto[span_certo[3]:]
        novo, _msg = _aplicar_estrutural(
            novo, {"op": "remover", "campo": campo,
                   "ocorrencia": ocorrencia})
        novo, h = _recalcular_hash_texto(novo)
        return novo, (f"Valor de {campo} colocado em {certo} e linha "
                      f"errada retirada. Hash recalculado: {h}")
    if op == "mover":
        campo, ocorrencia = dados_acao["campo"], dados_acao["ocorrencia"]
        span = _span_elemento(texto, campo, ocorrencia)
        if not span:
            return texto, f"Campo {campo} não encontrado (já corrigido?)."
        trecho = texto[span[0]:span[1]].strip()
        novo, _msg = _aplicar_estrutural(
            texto, {"op": "remover", "campo": campo, "ocorrencia": ocorrencia})
        # reinsere o trecho inteiro na posição certa do pai; o índice de
        # destino desconta o filho removido se ele estava antes
        posicao = dados_acao.get("antes_de_indice", -1)
        if dados_acao.get("de_indice", 999) < posicao:
            posicao -= 1
        pai_span = _span_elemento(novo, dados_acao["pai"],
                                  dados_acao["pai_ocorrencia"])
        if not pai_span:
            return texto, "Elemento pai não encontrado; nada movido."
        filhos = _filhos_spans(novo, pai_span[2], pai_span[3])
        if 0 <= posicao < len(filhos):
            alvo = filhos[posicao][0]
            ini_linha = novo.rfind("\n", 0, alvo) + 1
            indentacao = novo[ini_linha:alvo]
            if indentacao.strip():
                indentacao = "            "
            novo = (novo[:ini_linha] + indentacao + trecho + "\n"
                    + novo[ini_linha:])
        else:
            ini_linha = novo.rfind("\n", 0, pai_span[3]) + 1
            indentacao = novo[ini_linha:pai_span[3]]
            novo = (novo[:ini_linha] + indentacao + "    " + trecho + "\n"
                    + novo[ini_linha:])
        novo, h = _recalcular_hash_texto(novo)
        return novo, (f"{campo} movido para a posição certa em "
                      f"{dados_acao['pai']}. Hash recalculado: {h}")
    if op == "inserir":
        pai, pai_ocorrencia = dados_acao["pai"], dados_acao["pai_ocorrencia"]
        campo, valor = dados_acao["campo"], dados_acao.get("valor", "PREENCHER")
        posicao = dados_acao.get("antes_de_indice", -1)
        span = _span_elemento(texto, pai, pai_ocorrencia)
        if not span:
            return texto, f"Elemento pai {pai} não encontrado (já corrigido?)."
        _inicio, _fim, interno_ini, interno_fim = span
        filhos = _filhos_spans(texto, interno_ini, interno_fim)
        linha_nova = f"<{p}{campo}>{valor}</{p}{campo}>"
        if posicao is not None and 0 <= posicao < len(filhos):
            alvo = filhos[posicao][0]
            ini_linha = texto.rfind("\n", 0, alvo) + 1
            indentacao = texto[ini_linha:alvo]
            if indentacao.strip():
                indentacao = "            "
                novo = texto[:alvo] + linha_nova + "\n" + indentacao + texto[alvo:]
            else:
                novo = (texto[:ini_linha] + indentacao + linha_nova + "\n"
                        + texto[ini_linha:])
        else:
            # no fim do pai, antes do fechamento, com a indentação dele
            ini_linha = texto.rfind("\n", 0, interno_fim) + 1
            indentacao = texto[ini_linha:interno_fim]
            if indentacao.strip() == "" and ini_linha > interno_ini:
                novo = (texto[:ini_linha] + indentacao + "    " + linha_nova
                        + "\n" + texto[ini_linha:])
            else:
                novo = texto[:interno_fim] + linha_nova + texto[interno_fim:]
        if valor == "PREENCHER":
            return novo, (f"Linha {campo} inserida em {pai} com 'PREENCHER' "
                          "(destacado no editor). Troque pelo valor certo, "
                          "depois 'Recalcular erros' e 'Recalcular hash'.")
        novo, h = _recalcular_hash_texto(novo)
        return novo, (f"Linha {campo} inserida em {pai} com o valor "
                      f"{valor}. Hash recalculado: {h}")
    return texto, f"Conserto estrutural desconhecido: {op}"


# -------------------------------------------------------------- correções ---
def _remover_campo(texto, campo):
    padrao = re.compile(
        r"[ \t]*<(?:\w+:)?" + campo + r"(?:\s[^>]*)?>.*?</(?:\w+:)?" + campo + r">\s*\n?",
        re.DOTALL)
    novo, n = padrao.subn("", texto)
    if n == 0:  # elemento vazio <campo/>
        novo, n = re.subn(r"[ \t]*<(?:\w+:)?" + campo + r"(?:\s[^>]*)?/>\s*\n?", "", texto)
    return novo, n


def _remover_nome_contratado_executante(texto):
    """nomeContratado dentro de contratadoExecutante não existe na
    versão 4: remove direto, sem perguntar (regra de Elvis). O nome
    fica preservado em nomeContratadoSolicitante."""
    total = 0
    def limpar(m):
        nonlocal total
        bloco, n = _remover_campo(m.group(0), "nomeContratado")
        total += n
        return bloco
    novo = re.sub(
        r"<(?:\w+:)?contratadoExecutante(?:\s[^>]*)?>.*?</(?:\w+:)?contratadoExecutante>",
        limpar, texto, flags=re.DOTALL)
    return novo, total


def _inserir_regime(texto, valor="01", limite=None):
    p = prefixo(texto)
    inseridos = 0
    # Insere logo após cada abertura de dadosAtendimento sem regime próximo
    partes = re.split(r"(<(?:\w+:)?dadosAtendimento(?:\s[^>]*)?>)", texto)
    for i in range(1, len(partes), 2):
        if limite is not None and inseridos >= limite:
            break
        trecho_seguinte = partes[i + 1] if i + 1 < len(partes) else ""
        if "regimeAtendimento" not in trecho_seguinte.split("dadosAtendimento")[0][:400]:
            partes[i] = partes[i] + f"\n          <{p}regimeAtendimento>{valor}</{p}regimeAtendimento>"
            inseridos += 1
    return "".join(partes), inseridos


def _preencher_campo(texto, campo, ocorrencia, valor):
    """Preenche a ocorrência nº `ocorrencia` do campo (vazia, com
    PREENCHER ou com valor inválido) na linha certa. Retorna (texto, ok)."""
    padrao = re.compile(
        r"<((?:\w+:)?" + re.escape(campo) + r")((?:\s[^>]*)?)>([^<]*)"
        r"</(?:\w+:)?" + re.escape(campo) + r">"
        r"|<((?:\w+:)?" + re.escape(campo) + r")((?:\s[^>]*)?)/>")
    ocorrencias = list(padrao.finditer(texto))
    if ocorrencia >= len(ocorrencias):
        return texto, False
    m = ocorrencias[ocorrencia]
    nome = m.group(1) or m.group(4)
    attrs = m.group(2) or m.group(5) or ""
    return (texto[:m.start()] + f"<{nome}{attrs}>{valor}</{nome}>"
            + texto[m.end():]), True


def _recalcular_hash_texto(texto):
    root = ET.fromstring(texto.encode("iso-8859-1", "replace"))
    novo = calcular_hash(root)
    p = prefixo(texto)
    if re.search(r"<(?:\w+:)?hash(?:\s[^>]*)?>.*?</(?:\w+:)?hash>", texto, re.DOTALL):
        texto = re.sub(r"(<(?:\w+:)?hash(?:\s[^>]*)?>).*?(</(?:\w+:)?hash>)",
                       lambda m: m.group(1) + novo + m.group(2), texto, count=1, flags=re.DOTALL)
    elif re.search(r"<(?:\w+:)?epilogo(?:\s[^>]*)?>", texto):
        texto = re.sub(r"(<(?:\w+:)?epilogo(?:\s[^>]*)?>)",
                       lambda m: m.group(1) + f"\n    <{p}hash>{novo}</{p}hash>",
                       texto, count=1)
    else:
        texto = re.sub(r"(</(?:\w+:)?mensagemTISS>)",
                       f"  <{p}epilogo>\n    <{p}hash>{novo}</{p}hash>\n  </{p}epilogo>\n\\1",
                       texto, count=1)
    return texto, novo


def normalizar_nome_versao(texto, versao_destino="4.03.00"):
    """Renomeia automaticamente o elemento da versão para o nome da linha
    em que está validando (4.x: Padrao; 3.x: versaoPadrao) e recalcula o
    hash. Validando na versão apresentada 3.x, versaoPadrao fica como
    está; a troca para Padrao só acontece validando/convertendo na 4.x.

    Retorna (texto, mensagem_informativa|None). Só mexe no texto em
    memória/editor: o arquivo em disco continua intacto até o usuário
    salvar. XML inválido não é alterado. Como depois da renomeação o
    nome errado some, analisar de novo não repete a alteração (sem loop).
    """
    certo, errado = "Padrao", "versaoPadrao"
    try:
        root = ET.fromstring(texto.encode("iso-8859-1", "replace"))
    except ET.ParseError:
        return texto, None
    if not find_all(root, errado):
        return texto, None
    linha = linha_campo(texto, errado)
    novo = re.sub(r"<((?:\w+:)?)" + errado + r"(\s[^>]*)?(/?)>",
                  r"<\1" + certo + r"\2\3>", texto)
    novo = re.sub(r"</((?:\w+:)?)" + errado + r">",
                  r"</\1" + certo + ">", novo)
    novo, h = _recalcular_hash_texto(novo)
    mensagem = problema(
        "info",
        f"{errado} renomeado automaticamente para {certo} "
        f"(nome correto no XSD de todas as versões). Hash recalculado: {h}. "
        "A alteração está só no editor; o arquivo em disco não foi "
        "alterado até você salvar.",
        None, "", certo, linha=linha)
    return novo, mensagem


def _codigo_com_zero(campo, valor):
    """Código válido da tabela que é o valor só com zero(s) à esquerda
    (6 -> 06, 1 -> 01, 0 -> 00), quando a correspondência é única.
    Só campos de DOMINIOS (código de tabela): identificador, carteirinha
    e código livre nunca entram, porque ali zero à esquerda pode mudar
    o significado. Valor já válido ou sem correspondência: None."""
    dominio = DOMINIOS.get(campo)
    if not dominio or not valor or not valor.isdigit():
        return None
    candidatos = [c for c in dominio["valores"]
                  if c.isdigit() and len(c) > len(valor)
                  and int(c) == int(valor)]
    return candidatos[0] if len(candidatos) == 1 else None


def normalizar_zeros_dominio(texto):
    """Acerta automaticamente o zero à esquerda de campo de domínio
    numérico (20/12/2026: conselhoProfissional 6 já abre 06, sem
    virar erro para clicar). Retorna (texto, mensagem_info|None).
    Hash recalculado por último; valor sem correspondência única na
    tabela fica como está e continua erro normal com conserto guiado."""
    try:
        root = ET.fromstring(texto.encode("iso-8859-1", "replace"))
    except ET.ParseError:
        return texto, None
    acertos = []  # (campo, de, para, quantidade)
    novo = texto
    for campo in DOMINIOS:
        trocas = {}
        for e in find_all(root, campo):
            valor = (e.text or "").strip()
            certo = _codigo_com_zero(campo, valor)
            if certo:
                trocas.setdefault((valor, certo), 0)
                trocas[(valor, certo)] += 1
        for (valor, certo), qtd in trocas.items():
            novo, n = re.subn(
                r"(<(?:\w+:)?" + re.escape(campo) + r"(?:\s[^>]*)?>)\s*"
                + re.escape(valor) + r"\s*(</(?:\w+:)?"
                + re.escape(campo) + r">)",
                lambda m, c=certo: m.group(1) + c + m.group(2), novo)
            if n:
                acertos.append((campo, valor, certo, n))
    if not acertos:
        return texto, None
    novo, h = _recalcular_hash_texto(novo)
    total = sum(n for _c, _v, _p, n in acertos)
    detalhe = "; ".join(f"{campo} {valor}→{certo} ({n}x)"
                        for campo, valor, certo, n in acertos)
    mensagem = problema(
        "info",
        f"Zero à esquerda acertado automaticamente em {total} campo(s): "
        f"{detalhe}. Hash recalculado: {h}. A alteração está só no "
        "editor; o arquivo em disco não foi alterado até você salvar.",
        None, "", acertos[0][0],
        linha=linha_campo(novo, acertos[0][0]))
    return novo, mensagem


def analisar_com_normalizacao(texto, versao_destino="4.03.00", nome="",
                              tamanho=0, versao_validacao=None):
    """Normaliza o nome do elemento da versão e analisa o texto resultante.

    Retorna (texto_resultante, resumo|None, [problemas]). Valida primeiro
    na versão apresentada pelo arquivo (ou em versao_validacao, depois de
    converter); a renomeação automática usa o nome certo DESSA versão e
    entra como mensagem "info" — não conta como erro nem aviso — e a
    lista segue ordenar_problemas() (erros, avisos, info, hash por último).
    """
    # Versão em que vai validar, para normalizar o nome certo dela
    versao_validando = versao_validacao
    if not versao_validando:
        try:
            raiz = ET.fromstring(texto.encode("iso-8859-1", "replace"))
            apresentada = texto_de(raiz, "versaoPadrao", "Padrao")
        except ET.ParseError:
            apresentada = None
        versao_validando = (apresentada if apresentada and
                            re.fullmatch(r"\d+\.\d+\.\d+", apresentada)
                            else versao_destino)
    novo, info = normalizar_nome_versao(texto, versao_validando)
    # nomeBeneficiario saiu na versão 4 (LGPD): remove direto, sem
    # perguntar nem virar erro; só informa (regra de Elvis, 20/12/2026).
    info_nome = None
    info_exec = None
    if versao_validando.startswith("4."):
        novo, n_nome = _remover_campo(novo, "nomeBeneficiario")
        if n_nome:
            novo, h = _recalcular_hash_texto(novo)
            info_nome = problema(
                "info",
                f"Informação: removidos {n_nome} nomeBeneficiario "
                f"automaticamente — o campo não existe na versão "
                f"{versao_validando} (LGPD). Hash recalculado: {h}. "
                "A alteração está só no editor; o arquivo em disco "
                "não foi alterado até você salvar. Atenção: depois "
                "disso não dá para voltar para a versão 3, porque o "
                "nome removido não volta.",
                None, "", "nomeBeneficiario",
                linha=None, campo="nomeBeneficiario")
    if versao_validando.startswith("4."):
        novo, n_exec = _remover_nome_contratado_executante(novo)
        if n_exec:
            novo, h = _recalcular_hash_texto(novo)
            info_exec = problema(
                "info",
                f"Informação: removidos {n_exec} nomeContratado do "
                f"contratadoExecutante automaticamente — o campo não "
                f"existe na versão {versao_validando}; o nome fica em "
                f"nomeContratadoSolicitante. Hash recalculado: {h}. "
                "A alteração está só no editor até você salvar.",
                None, "", "nomeContratado",
                linha=None, campo="nomeContratado")
    novo, info_zero = normalizar_zeros_dominio(novo)
    # sequencialItem faltante/repetido/fora de ordem: corrige já ao
    # abrir/analisar (e também na conversão), sem perguntar, porque é
    # obrigatório e o valor certo é certeza (20/12/2026). Não
    # vira erro: entra como mensagem informativa, só para a pessoa
    # saber que o arquivo tinha o problema. Hash recalculado por último.
    novo, descricao_seq = normalizar_sequencial_item(novo, versao_validando)
    info_seq = None
    if descricao_seq:
        novo, h = _recalcular_hash_texto(novo)
        info_seq = problema(
            "info",
            f"{descricao_seq} Hash recalculado: {h}. A alteração está "
            "só no editor; o arquivo em disco não foi alterado até "
            "você salvar.",
            None, "", "sequencialItem",
            linha=linha_campo(novo, "sequencialItem"),
            campo="sequencialItem")
    resumo, problemas = analisar(novo, versao_destino, nome, tamanho,
                                 versao_validacao=versao_validacao)
    infos = [i for i in (info, info_nome, info_exec, info_zero, info_seq) if i]
    if infos:
        problemas = ordenar_problemas(infos + problemas)
    return novo, resumo, problemas


def _modelo_exige_sequencial(modelo):
    """True se o modelo de conteúdo tem sequencialItem obrigatório como
    filho direto (sem entrar no tipo de outro elemento filho)."""
    if not isinstance(modelo, list) or not modelo:
        return False
    if modelo[0] == "e":
        return modelo[1] == "sequencialItem" and bool(modelo[3])
    if modelo[0] in ("s", "c"):
        return any(_modelo_exige_sequencial(f) for f in modelo[3])
    return False


def _itens_com_sequencial(dados):
    """{nome_do_item: modelo} dos elementos cujo conteúdo exige
    sequencialItem obrigatório no XSD da versão de destino (ex.:
    procedimentoExecutado, despesa, procedimentoRealizado). Derivado do
    esquema oficial embutido: na 3.03.01, onde o campo não existe,
    retorna vazio e nada é inserido."""
    tipos_item = {}
    for tipo, modelo in dados["c"].items():
        resolvido = _modelo_do_tipo(dados, modelo)
        if _modelo_exige_sequencial(resolvido):
            tipos_item[tipo] = resolvido
    itens = {}

    def visitar_modelo(modelo):
        if not isinstance(modelo, list) or not modelo:
            return
        if modelo[0] == "e":
            _t, nome, tipo, _mn, _mx = modelo
            if isinstance(tipo, str) and tipo in tipos_item:
                itens.setdefault(nome, tipos_item[tipo])
            elif isinstance(tipo, list):
                resolvido = _modelo_do_tipo(dados, tipo)
                if _modelo_exige_sequencial(resolvido):
                    itens.setdefault(nome, resolvido)
                visitar_modelo(resolvido)
            return
        if modelo[0] in ("s", "c"):
            for filho in modelo[3]:
                visitar_modelo(filho)

    for modelo in dados["c"].values():
        visitar_modelo(_modelo_do_tipo(dados, modelo))
    for modelo in dados["g"].values():
        visitar_modelo(_modelo_do_tipo(dados, modelo))
    return itens


def normalizar_sequencial_item(texto, versao_destino):
    """sequencialItem automático ao ABRIR e ao converter (20/12/2026): o campo é obrigatório, então o programa já coloca sem
    perguntar — insere onde falta, no lugar certo, e renumera repetido/
    fora de ordem/faltante no meio para 1, 2, 3... dentro de cada
    container (procedimentos e outras despesas têm sequências próprias).
    Retorna (novo_texto, descrição_informativa|None); quem chamou mostra
    como informação (nunca erro) e recalcula o hash por último."""
    dados = _xsd().get(versao_destino)
    if not dados:
        return texto, None
    itens_modelo = _itens_com_sequencial(dados)
    if not itens_modelo:
        return texto, None
    try:
        root = ET.fromstring(texto.encode("iso-8859-1", "replace"))
    except ET.ParseError:
        return texto, None
    pais = {id(f): p for p in root.iter() for f in p}
    ocorrencia = {}
    contagem = {}
    for e in root.iter():
        nome = local(e.tag)
        ocorrencia[id(e)] = contagem.get(nome, 0)
        contagem[nome] = contagem.get(nome, 0) + 1
    # itens na ordem do documento, numerados dentro do próprio container
    grupos = {}
    itens = []
    for e in root.iter():
        nome = local(e.tag)
        if nome not in itens_modelo:
            continue
        # Mesmo nome pode ser container em outra guia (procedimentos-
        # Executados do SP/SADT contém procedimentoExecutado; na guia
        # odonto cada procedimentosExecutados é o próprio item). Só é
        # item se o conteúdo combina com o modelo dele.
        nomes_modelo = _nomes_do_modelo(itens_modelo[nome])
        filhos_nomes = [local(f.tag) for f in e]
        if filhos_nomes and not (set(filhos_nomes) & nomes_modelo):
            continue
        pai = pais.get(id(e))
        chave = (id(pai), nome)
        grupos[chave] = grupos.get(chave, 0) + 1
        span = _span_elemento(texto, nome, ocorrencia[id(e)])
        if span:
            seq_el = _filho(e, "sequencialItem")
            bruto = (seq_el.text or "").strip() if seq_el is not None else None
            valor_original = (int(bruto) if bruto and bruto.isdigit()
                              else bruto)
            itens.append([e, nome, grupos[chave], list(span),
                          chave, valor_original])
    if not itens:
        return texto, None
    p = prefixo(texto)
    inseridos = renumerados = 0
    novo = texto
    # de trás para frente: os spans dos itens anteriores não deslocam;
    # item que contém outro tem o fim ajustado pelo tamanho da troca
    itens.sort(key=lambda item: item[3][0], reverse=True)
    for indice_item, (e, nome, numero, span, _chave, _orig) in enumerate(itens):
        ini, fim, ini_interno, fim_interno = span
        filhos = _filhos_spans(novo, ini_interno, fim_interno)
        nomes_filhos = []
        for f_ini, f_fim in filhos:
            m = re.match(r"<(?:\w+:)?([\w.-]+)", novo[f_ini:f_fim])
            nomes_filhos.append(m.group(1) if m else "")
        modelo = itens_modelo[nome]
        ordem_seq = _ordem_no_modelo(modelo, "sequencialItem") or 1
        # posição certa: antes do primeiro filho que vem depois dele
        posicao = len(filhos)
        for i, nome_filho in enumerate(nomes_filhos):
            if nome_filho == "sequencialItem":
                continue
            ordem = _ordem_no_modelo(modelo, nome_filho)
            if ordem is not None and ordem > ordem_seq:
                posicao = i
                break
        indice_seq = (nomes_filhos.index("sequencialItem")
                      if "sequencialItem" in nomes_filhos else None)
        valor_atual = None
        if indice_seq is not None:
            seq_el = _filho(e, "sequencialItem")
            valor_atual = (seq_el.text or "").strip() if seq_el is not None \
                else None
        # índice que a linha deve ocupar entre os filhos atuais
        indice_certo = posicao - 1 if (indice_seq is not None
                                       and indice_seq < posicao) else posicao
        if (indice_seq is not None and valor_atual == str(numero)
                and indice_seq == indice_certo):
            continue  # já certo: não mexe
        # indentação dos filhos (a do primeiro filho, ou a do pai + 2)
        indentacao = None
        for f_ini, _f_fim in filhos:
            ini_linha = novo.rfind("\n", 0, f_ini) + 1
            if novo[ini_linha:f_ini].strip() == "":
                indentacao = novo[ini_linha:f_ini]
                break
        if indentacao is None:
            ini_linha = novo.rfind("\n", 0, ini) + 1
            base = novo[ini_linha:ini]
            indentacao = (base if base.strip() == "" else "") + "  "
        linha_seq = f"{indentacao}<{p}sequencialItem>{numero}</{p}sequencialItem>\n"
        # monta o trecho sem a linha antiga (se houver) e com a nova no
        # lugar certo, trabalhando em coordenadas relativas ao trecho
        partes = []
        cursor = ini
        inseriu = False
        for i, (f_ini, f_fim) in enumerate(filhos):
            if i == posicao:
                segmento = novo[cursor:f_ini]
                # o segmento termina com a indentação do filho seguinte:
                # ela vai para depois da linha inserida, não antes
                ini_linha = novo.rfind("\n", 0, f_ini) + 1
                indent_filho = novo[ini_linha:f_ini]
                if indent_filho.strip() == "" and segmento.endswith(indent_filho):
                    segmento = segmento[:-len(indent_filho)]
                if segmento and not segmento.endswith("\n"):
                    segmento += "\n"
                partes.append(segmento)
                partes.append(linha_seq)
                partes.append(indent_filho if indent_filho.strip() == ""
                              else indentacao)
                cursor = f_ini
                inseriu = True
            if i == indice_seq:
                # pula a linha antiga inteira (indentação + quebra)
                partes.append(novo[cursor:f_ini])
                cursor = f_fim
                if novo[cursor:cursor + 1] == "\n":
                    cursor += 1
                # a indentação da linha antiga já ficou no texto anterior
                if partes[-1].endswith(indentacao):
                    partes[-1] = partes[-1][:-len(indentacao)]
                continue
        partes.append(novo[cursor:fim])
        if not inseriu:
            # sem filho depois dele: entra antes do fechamento do item
            fechamento = partes[-1].rfind("</")
            if fechamento == -1:
                continue
            antes = partes[-1][:fechamento]
            if antes and not antes.endswith("\n"):
                antes += "\n"
            ini_linha = antes.rfind("\n") + 1
            if antes[ini_linha:].strip() == "":
                antes = antes[:ini_linha]
            partes[-1] = antes + linha_seq + indentacao[:-2] \
                + partes[-1][fechamento:]
        trecho_novo = "".join(partes)
        delta = len(trecho_novo) - (fim - ini)
        novo = novo[:ini] + trecho_novo + novo[fim:]
        if delta:
            for outro in itens[indice_item + 1:]:
                o_ini, o_fim, o_ini_int, o_fim_int = outro[3]
                if o_ini >= fim:
                    outro[3] = [o_ini + delta, o_fim + delta,
                                o_ini_int + delta, o_fim_int + delta]
                elif o_ini < ini and o_fim > fim:
                    outro[3] = [o_ini, o_fim + delta, o_ini_int,
                                o_fim_int + delta if o_fim_int > fim
                                else o_fim_int]
        if indice_seq is None:
            inseridos += 1
        else:
            renumerados += 1
    total = inseridos + renumerados
    if not total:
        return texto, None
    # O que o arquivo tinha, por container, na ordem dos itens
    por_container = {}
    for _e, _nome, _numero, _span, chave, valor_original in sorted(
            itens, key=lambda item: item[3][0]):
        por_container.setdefault(chave, []).append(valor_original)
    sequencias_ruins = []
    for valores in por_container.values():
        esperado = list(range(1, len(valores) + 1))
        if valores != esperado:
            sequencias_ruins.append((valores, esperado))
    if inseridos and not renumerados:
        descricao = (
            f"Informação: o arquivo veio sem sequencialItem em "
            f"{inseridos} item(ns); inserido automaticamente no lugar "
            "certo (obrigatório, começa no 1 sem repetir).")
    elif renumerados and not inseridos and len(sequencias_ruins) == 1:
        valores, esperado = sequencias_ruins[0]
        encontrados = ", ".join(str(v) for v in valores)
        certos = ", ".join(str(v) for v in esperado)
        if len(set(valores)) != len(valores):
            problema_txt = f"havia sequencialItem repetido ({encontrados})"
        else:
            problema_txt = (f"o sequencialItem estava fora de ordem "
                            f"({encontrados})")
        descricao = (
            f"Informação: {problema_txt}; renumerado automaticamente "
            f"para {certos} (obrigatório, começa no 1 sem repetir).")
    else:
        partes = []
        if inseridos:
            partes.append(f"sem sequencialItem em {inseridos} item(ns)")
        if renumerados:
            exemplos = "; ".join(
                ", ".join("(faltando)" if v is None else str(v)
                          for v in valores)
                for valores, _esperado in sequencias_ruins[:3])
            partes.append(
                f"sequencialItem repetido/fora de ordem em "
                f"{renumerados} item(ns)"
                + (f" (encontrado: {exemplos})" if exemplos else ""))
        descricao = (
            "Informação: o arquivo tinha problema no sequencialItem ("
            + "; ".join(partes)
            + "); corrigido automaticamente para 1, 2, 3... em cada "
              "guia/container (obrigatório, começa no 1 sem repetir).")
    return novo, descricao


def aplicar_acao(texto, acao, versao_destino="4.03.00"):
    """Aplica UMA correção escolhida pelo usuário. Retorna (novo_texto, descrição).
    O hash é recalculado no fim de qualquer alteração de conteúdo, exceto
    quando a própria ação é só inserir campo para preencher (aí o usuário
    preenche e recalcula depois)."""
    p = prefixo(texto)
    if acao.startswith("estrutural:"):
        return _aplicar_estrutural(texto, json.loads(acao.split(":", 1)[1]))
    if acao == "recalcular_hash" or acao == "inserir_hash":
        novo, h = _recalcular_hash_texto(texto)
        return novo, f"Hash recalculado: {h}"
    if acao.startswith("renumerar_sequencial:"):
        _, container, ocorrencia_container = acao.split(":")
        span = _span_elemento(texto, container, int(ocorrencia_container))
        if not span:
            return texto, f"{container} não encontrado (já corrigido?)."
        itens = _filhos_spans(texto, span[2], span[3])
        novo = texto
        # de trás para frente para os spans não deslocarem
        for indice in range(len(itens) - 1, -1, -1):
            ini, fim = itens[indice]
            trecho = novo[ini:fim]
            numero = str(indice + 1)
            if re.search(r"<(?:\w+:)?sequencialItem(?:\s[^>]*)?>", trecho):
                trecho = re.sub(
                    r"(<(?:\w+:)?sequencialItem(?:\s[^>]*)?>)[^<]*"
                    r"(</(?:\w+:)?sequencialItem>)",
                    lambda m: m.group(1) + numero + m.group(2), trecho,
                    count=1)
                trecho = re.sub(r"<(?:\w+:)?sequencialItem(?:\s[^>]*)?/>",
                                f"<{p}sequencialItem>{numero}"
                                f"</{p}sequencialItem>", trecho, count=1)
            else:
                trecho = re.sub(r"(<(?:\w+:)?[\w.-]+(?:\s[^>]*)?>)",
                                r"\1" + f"\n            <{p}sequencialItem>"
                                f"{numero}</{p}sequencialItem>",
                                trecho, count=1)
            novo = novo[:ini] + trecho + novo[fim:]
        novo, h = _recalcular_hash_texto(novo)
        return novo, (f"sequencialItem renumerados para 1 a {len(itens)} "
                      f"em {container}. Hash recalculado: {h}")
    if acao.startswith("preencher_campo:"):
        # Valor escolhido na tabela de domínio: preenche a ocorrência
        # certa do campo e recalcula o hash por último.
        _, campo, ocorrencia, valor = acao.split(":", 3)
        novo, ok = _preencher_campo(texto, campo, int(ocorrencia), valor)
        if not ok:
            return texto, f"Campo {campo} não encontrado (já corrigido?)."
        novo, h = _recalcular_hash_texto(novo)
        descricao = DOMINIOS.get(campo, {}).get("valores", {}).get(valor, "")
        return novo, (f"{campo} preenchido com {valor}"
                      + (f" ({descricao})" if descricao else "")
                      + f". Hash recalculado: {h}")
    if acao.startswith("inserir_regime_um_valor:"):
        valor = acao.split(":", 1)[1]
        novo, n = _inserir_regime(texto, valor, limite=1)
        novo, h = _recalcular_hash_texto(novo)
        descricao = DOMINIOS["regimeAtendimento"]["valores"].get(valor, "")
        return novo, (f"Inserido regimeAtendimento={valor}"
                      + (f" ({descricao})" if descricao else "")
                      + f" em {n} guia(s). Hash recalculado: {h}")
    if acao.startswith("inserir_regime_valor:"):
        valor = acao.split(":", 1)[1]
        novo, n = _inserir_regime(texto, valor)
        novo, h = _recalcular_hash_texto(novo)
        descricao = DOMINIOS["regimeAtendimento"]["valores"].get(valor, "")
        return novo, (f"Inserido regimeAtendimento={valor}"
                      + (f" ({descricao})" if descricao else "")
                      + f" em {n} guia(s). Hash recalculado: {h}")
    if acao.startswith("inserir_versao_valor:"):
        valor = acao.split(":", 1)[1]
        nome_certo = "Padrao"
        novo = re.sub(r"(</(?:\w+:)?cabecalho>)",
                      f"    <{p}{nome_certo}>{valor}</{p}{nome_certo}>\n\\1",
                      texto, count=1)
        novo, h = _recalcular_hash_texto(novo)
        return novo, f"Inserido {nome_certo} {valor}. Hash recalculado: {h}"
    if acao.startswith("remover:"):
        campo = acao.split(":", 1)[1]
        novo, n = _remover_campo(texto, campo)
        novo, h = _recalcular_hash_texto(novo)
        return novo, f"Removidos {n} campo(s) {campo}. Hash recalculado: {h}"
    if acao == "inserir_regime":
        novo, n = _inserir_regime(texto)
        novo, h = _recalcular_hash_texto(novo)
        return novo, f"Inserido regimeAtendimento=01 em {n} guia(s). Hash recalculado: {h}"
    if acao.startswith("trocar_codigo:"):
        _, campo, antigo, novo_valor = acao.split(":")
        novo, n = re.subn(
            r"(<(?:\w+:)?" + re.escape(campo) + r"(?:\s[^>]*)?>)\s*"
            + re.escape(antigo) + r"\s*(</(?:\w+:)?" + re.escape(campo) + r">)",
            lambda m: m.group(1) + novo_valor + m.group(2), texto)
        novo, h = _recalcular_hash_texto(novo)
        return novo, (f"{campo} trocado de {antigo} para {novo_valor} em {n} "
                      f"guia(s). Hash recalculado: {h}")
    if acao.startswith("renomear_versao:"):
        # Mantido por compatibilidade; na tela a renomeação já acontece
        # automaticamente ao abrir/analisar (normalizar_nome_versao).
        certo = acao.split(":", 1)[1]
        destino = "4.03.00" if certo == "Padrao" else "3.03.01"
        novo, info = normalizar_nome_versao(texto, destino)
        if info:
            return novo, info["mensagem"]
        return texto, f"O elemento da versão já está como {certo}; nada renomeado."
    if acao.startswith("remover_vazio:"):
        _, campo, indice = acao.split(":")
        indice = int(indice)
        padrao = re.compile(
            r"[ \t]*(?:<(?:\w+:)?" + re.escape(campo) + r"(?:\s[^>]*)?>\s*</(?:\w+:)?"
            + re.escape(campo) + r">|<(?:\w+:)?" + re.escape(campo)
            + r"(?:\s[^>]*)?/>)[ \t]*\n?")
        ocorrencias = list(padrao.finditer(texto))
        if indice >= len(ocorrencias):
            return texto, f"Campo vazio {campo} não encontrado (já removido?)."
        m = ocorrencias[indice]
        novo = texto[:m.start()] + texto[m.end():]
        novo, h = _recalcular_hash_texto(novo)
        return novo, f"Removido o elemento vazio {campo}. Hash recalculado: {h}"
    if acao.startswith("preencher_vazio:"):
        # Campo obrigatório em branco: coloca PREENCHER naquela ocorrência
        # (destacado no editor) para o usuário completar — não remove.
        _, campo, indice = acao.split(":")
        indice = int(indice)
        padrao = re.compile(
            r"<((?:\w+:)?" + re.escape(campo) + r")((?:\s[^>]*)?)>\s*</(?:\w+:)?"
            + re.escape(campo) + r">|<((?:\w+:)?" + re.escape(campo)
            + r")((?:\s[^>]*)?)/>")
        ocorrencias = list(padrao.finditer(texto))
        if indice >= len(ocorrencias):
            return texto, f"Campo vazio {campo} não encontrado (já preenchido?)."
        m = ocorrencias[indice]
        nome = m.group(1) or m.group(3)
        attrs = m.group(2) or m.group(4) or ""
        novo = (texto[:m.start()] + f"<{nome}{attrs}>PREENCHER</{nome}>"
                + texto[m.end():])
        return novo, (f"Campo obrigatório {campo} marcado com 'PREENCHER' "
                      "(destacado no editor). Troque pelo valor certo, depois "
                      "'Recalcular erros' e 'Recalcular hash'.")
    if acao == "inserir_nome_solicitante":
        modelo = f"<{p}nomeContratadoSolicitante>PREENCHER</{p}nomeContratadoSolicitante>"
        inseridos = 0

        def completar(m):
            nonlocal inseridos
            bloco = m.group(0)
            if "nomeContratadoSolicitante" in bloco:
                return bloco
            inseridos += 1
            return re.sub(r"(</(?:\w+:)?contratadoSolicitante>)",
                          r"\1\n            " + modelo, bloco, count=1)

        novo = re.sub(r"<(?:\w+:)?dadosSolicitante(?:\s[^>]*)?>.*?</(?:\w+:)?dadosSolicitante>",
                      completar, texto, flags=re.DOTALL)
        return novo, (f"Inserido nomeContratadoSolicitante com 'PREENCHER' em "
                      f"{inseridos} guia(s) (destacado no editor). Troque pelo nome "
                      "certo, depois 'Recalcular erros' e 'Recalcular hash'.")
    if acao.startswith("inserir_campo_guia:"):
        campo = acao.split(":", 1)[1]
        modelo = f"<{p}{campo}>PREENCHER</{p}{campo}>"
        inseridos = 0

        def completar_guia(m):
            nonlocal inseridos
            bloco = m.group(0)
            if re.search(r"<(?:\w+:)?" + campo + r"(?:\s[^>]*)?>[^<]+", bloco):
                return bloco
            inseridos += 1
            return re.sub(r"(<(?:\w+:)?cabecalhoGuia(?:\s[^>]*)?>)",
                          r"\1\n            " + modelo, bloco, count=1)

        novo = re.sub(r"<(?:\w+:)?cabecalhoGuia(?:\s[^>]*)?>.*?</(?:\w+:)?cabecalhoGuia>",
                      completar_guia, texto, flags=re.DOTALL)
        return novo, (f"Inserido {campo} com 'PREENCHER' em {inseridos} guia(s) "
                      "(destacado no editor). Troque pelo valor certo, depois "
                      "'Recalcular erros' e 'Recalcular hash'.")
    if acao == "inserir_versao":
        nome_certo = "Padrao"
        novo = re.sub(r"(</(?:\w+:)?cabecalho>)",
                      f"    <{p}{nome_certo}>{versao_destino}</{p}{nome_certo}>\n\\1",
                      texto, count=1)
        novo, h = _recalcular_hash_texto(novo)
        return novo, f"Inserido {nome_certo} {versao_destino}. Hash recalculado: {h}"
    if acao.startswith("inserir_campo:"):
        campo = acao.split(":", 1)[1]
        valor = "ENVIO_LOTE_GUIAS" if campo == "tipoTransacao" else "PREENCHER"
        modelo = f"<{p}{campo}>{valor}</{p}{campo}>"
        if campo == "registroANS":
            if re.search(r"<(?:\w+:)?destino(?:\s[^>]*)?>", texto):
                novo = re.sub(r"(<(?:\w+:)?destino(?:\s[^>]*)?>)",
                              lambda m: m.group(1) + "\n        " + modelo, texto, count=1)
            else:
                novo = re.sub(r"(</(?:\w+:)?cabecalho>)",
                              f"    <{p}destino>\n      {modelo}\n    </{p}destino>\n\\1",
                              texto, count=1)
        elif campo == "tipoTransacao":
            novo = re.sub(r"(<(?:\w+:)?identificacaoTransacao(?:\s[^>]*)?>)",
                          lambda m: m.group(1) + "\n        " + modelo, texto, count=1)
            if novo == texto:
                novo = re.sub(r"(</(?:\w+:)?cabecalho>)", "    " + modelo + "\n\\1",
                              texto, count=1)
        elif campo in ("sequencialTransacao", "dataRegistroTransacao", "horaRegistroTransacao"):
            novo = re.sub(r"(</(?:\w+:)?tipoTransacao>)",
                          "\\1\n        " + modelo, texto, count=1)
            if novo == texto:
                novo = re.sub(r"(</(?:\w+:)?cabecalho>)", "    " + modelo + "\n\\1",
                              texto, count=1)
        else:
            novo = texto
        if campo == "tipoTransacao":
            novo, h = _recalcular_hash_texto(novo)
            return novo, f"Campo tipoTransacao inserido (ENVIO_LOTE_GUIAS). Hash recalculado: {h}"
        return novo, (f"Campo {campo} inserido com 'PREENCHER' (destacado no editor). "
                      "Troque pelo valor certo, depois 'Recalcular erros' e 'Recalcular hash'.")
    if acao.startswith("arredondar_valor:"):
        # Arredonda todas as ocorrências daquele campo com aquele valor
        # escrito para 2 casas (half-up) e recalcula o hash.
        _, campo, escrito = acao.split(":", 2)
        valor = parse_valor(escrito)
        if valor is None:
            return texto, f"Valor {escrito} não reconhecido; nada arredondado."
        corrigido = fmt_valor_xml(valor)
        novo, n = re.subn(
            r"(<(?:\w+:)?" + re.escape(campo) + r"(?:\s[^>]*)?>)\s*"
            + re.escape(escrito) + r"\s*(</(?:\w+:)?" + re.escape(campo) + r">)",
            lambda m: m.group(1) + corrigido + m.group(2), texto)
        novo, h = _recalcular_hash_texto(novo)
        return novo, (f"{campo} arredondado de {escrito} para {corrigido} "
                      f"em {n} ocorrência(s). Hash recalculado: {h}")
    if acao.startswith("ajustar_valor_item:"):
        # Ajusta o valorTotal do item executado nº indice (na ordem do
        # documento) para unitário × quantidade × fator, 2 casas half-up.
        indice_item = int(acao.split(":", 1)[1])
        blocos = list(re.finditer(
            r"<(?:\w+:)?procedimentoExecutado(?:\s[^>]*)?>.*?"
            r"</(?:\w+:)?procedimentoExecutado>", texto, re.DOTALL))
        if indice_item >= len(blocos):
            return texto, "Item executado não encontrado (já corrigido?)."
        m = blocos[indice_item]
        bloco = m.group(0)

        def campo_do_bloco(nome):
            mm = re.search(r"<(?:\w+:)?" + nome + r"(?:\s[^>]*)?>([^<]*)<", bloco)
            return parse_valor(mm.group(1)) if mm else None

        unitario = campo_do_bloco("valorUnitario")
        if unitario is None:
            return texto, "Item sem valorUnitario; nada ajustado."
        quantidade = campo_do_bloco("quantidadeExecutada") or Decimal("1")
        fator = campo_do_bloco("reducaoAcrescimo") or Decimal("1")
        esperado = fmt_valor_xml(unitario * quantidade * fator)
        bloco_novo, n = re.subn(
            r"(<(?:\w+:)?valorTotal(?:\s[^>]*)?>)[^<]*"
            r"(</(?:\w+:)?valorTotal>)",
            lambda mm: mm.group(1) + esperado + mm.group(2), bloco, count=1)
        if not n:
            return texto, "Item sem valorTotal; nada ajustado."
        novo = texto[:m.start()] + bloco_novo + texto[m.end():]
        novo, h = _recalcular_hash_texto(novo)
        return novo, (f"valorTotal do item ajustado para {esperado} "
                      f"(unitário × quantidade). Hash recalculado: {h}")
    if acao == "ajustar_valor_total":
        # Cada valorTotalGeral (ou valorTotal numérico) de guia recebe a soma
        # dos itens daquela guia, na ordem em que aparecem no texto.
        root = ET.fromstring(texto.encode("iso-8859-1", "replace"))
        # Ocorrências de valorTotalGeral no texto, na ordem das guias
        guias_campo = [d for d in somar_valores(root)["detalhe"]
                       if d["campo_informado"] == "valorTotalGeral"]
        ajustes = [d for d in guias_campo if d["tem_itens"]
                   and d["informado"] != d["somado"]]
        indice = iter(range(len(guias_campo)))

        def trocar(m):
            d = guias_campo[next(indice)]
            if d in ajustes:
                return m.group(1) + fmt_valor_xml(d["somado"]) + m.group(2)
            return m.group(0)

        novo = re.sub(
            r"(<(?:\w+:)?valorTotalGeral(?:\s[^>]*)?>)[^<]*"
            r"(</(?:\w+:)?valorTotalGeral>)", trocar, texto)
        novo, h = _recalcular_hash_texto(novo)
        total = sum(d["somado"] for d in ajustes)
        return novo, (f"Valor total informado ajustado para a soma das guias "
                      f"({len(ajustes)} guia(s), {fmt_brl(total)}). "
                      f"Hash recalculado: {h}")
    if acao == "ajustar_componentes_valor":
        # Ajusta guia por guia, dentro do bloco de cada uma: fila global
        # por campo desalinhava quando uma guia não tinha o componente.
        root = ET.fromstring(texto.encode("iso-8859-1", "replace"))
        guias = [e for e in root.iter() if local(e.tag) in TIPOS_GUIA]
        esperados = [componentes_esperados(g)
                     if _filho(g, "valorTotal") is not None
                     and len(_filho(g, "valorTotal")) else None
                     for g in guias]
        indice = [0]
        def ajustar_guia(m):
            if indice[0] >= len(esperados):
                return m.group(0)
            esperado_comp = esperados[indice[0]]
            indice[0] += 1
            if esperado_comp is None:
                return m.group(0)
            bloco = m.group(0)
            valores = dict(esperado_comp)
            valores["valorTotalGeral"] = sum(
                esperado_comp.values(), Decimal("0"))
            for campo_comp, valor in valores.items():
                bloco = re.sub(
                    r"(<(?:\w+:)?" + campo_comp + r"(?:\s[^>]*)?>)[^<]*"
                    r"(</(?:\w+:)?" + campo_comp + r">)",
                    lambda mm, v=valor: mm.group(1) + fmt_valor_xml(v) + mm.group(2),
                    bloco, count=1)
            return bloco
        padrao_guias = "|".join(TIPOS_GUIA)
        novo = re.sub(
            r"<(?:\w+:)?(?:" + padrao_guias + r")(?:\s[^>]*)?>.*?"
            r"</(?:\w+:)?(?:" + padrao_guias + r")>",
            ajustar_guia, texto, flags=re.DOTALL)
        novo, h = _recalcular_hash_texto(novo)
        return novo, ("Componentes do valorTotal e valorTotalGeral "
                      f"ajustados para as somas reais. Hash recalculado: {h}")
    if acao == "corrigir_data":
        novo = texto
        m = re.search(r"(\d{2})/(\d{2})/(\d{4})", texto)
        if m:
            novo = texto[:m.start()] + f"{m.group(3)}-{m.group(2)}-{m.group(1)}" + texto[m.end():]
        novo, h = _recalcular_hash_texto(novo)
        return novo, f"Data convertida para AAAA-MM-DD. Hash recalculado: {h}"
    if acao == "converter":
        descricoes = []
        # Nome do elemento da versão conforme a linha: 4.x = Padrao, 3.x = versaoPadrao
        nome_certo, nome_errado = "Padrao", "versaoPadrao"
        novo = texto
        if re.search(r"<(?:\w+:)?" + nome_errado + r"(?:\s[^>]*)?>", novo):
            novo = re.sub(r"<((?:\w+:)?)" + nome_errado + r"(\s[^>]*)?>",
                          r"<\1" + nome_certo + r"\2>", novo)
            novo = re.sub(r"</((?:\w+:)?)" + nome_errado + r">",
                          r"</\1" + nome_certo + ">", novo)
            descricoes.append(f"elemento da versão renomeado para {nome_certo}")
        novo = re.sub(r"(<(?:\w+:)?" + nome_certo + r"(?:\s[^>]*)?>).*?(</(?:\w+:)?"
                      + nome_certo + r">)",
                      lambda m: m.group(1) + versao_destino + m.group(2),
                      novo, count=1, flags=re.DOTALL)
        descricoes.append(f"versão alterada para {versao_destino}")
        if versao_destino.startswith("3.") and "nomeBeneficiario" not in novo:
            descricoes.append(
                "ATENÇÃO: este arquivo não tem nomeBeneficiario (foi "
                "removido na versão 4 por LGPD e não volta); na versão "
                "3 o campo faz falta e precisará ser preenchido à mão")
        if versao_destino.startswith("4."):
            for campo, mapa in MAPEAMENTOS_CODIGO_4X.items():
                for antigo, novo_valor in mapa.items():
                    novo, n = re.subn(
                        r"(<(?:\w+:)?" + re.escape(campo) + r"(?:\s[^>]*)?>)\s*"
                        + re.escape(antigo) + r"\s*(</(?:\w+:)?"
                        + re.escape(campo) + r">)",
                        lambda m, v=novo_valor: m.group(1) + v + m.group(2), novo)
                    if n:
                        descricoes.append(
                            f"{campo} {antigo} trocado para {novo_valor} em {n} guia(s)")
        if versao_destino.startswith("4."):
            novo, n = _remover_campo(novo, "nomeBeneficiario")
            if n:
                descricoes.append(
                    f"removidos {n} nomeBeneficiario (não existe na "
                    "versão 4, LGPD)")
        if versao_destino.startswith("4."):
            novo, n = _remover_nome_contratado_executante(novo)
            if n:
                descricoes.append(
                    f"removidos {n} nomeContratado do executante "
                    "(não existe na versão 4)")
        if versao_destino >= "4.03":
            # regime só onde falta
            novo, n = _inserir_regime(novo)
            if n:
                descricoes.append(f"regimeAtendimento=01 inserido em {n} guia(s)")
        # sequencialItem é obrigatório: na conversão já coloca/renumera
        # sem perguntar (20/12/2026); só informa no status.
        novo, descricao_seq = normalizar_sequencial_item(novo, versao_destino)
        if descricao_seq:
            descricoes.append(descricao_seq)
        novo, info_zero = normalizar_zeros_dominio(novo)
        if info_zero:
            descricoes.append(info_zero["mensagem"].split(". Hash")[0])
        novo, h = _recalcular_hash_texto(novo)
        return novo, "Conversão aplicada: " + "; ".join(descricoes) + f". Hash recalculado: {h}"
    raise ValueError(f"Ação desconhecida: {acao}")

# ------------------------------------------- preencher para todos (domínio) --
def _versao_validando_texto(texto, versao_validacao=None,
                            versao_destino="4.03.00"):
    if versao_validacao:
        return versao_validacao
    try:
        root = ET.fromstring(texto.encode("iso-8859-1", "replace"))
        apresentada = texto_de(root, "versaoPadrao", "Padrao")
    except ET.ParseError:
        apresentada = None
    return (apresentada if apresentada and
            re.fullmatch(r"\d+\.\d+\.\d+", apresentada) else versao_destino)


def _fora_de_sequencia(problema):
    return bool(problema and "fora da sequência" in problema.get("mensagem", "")
                and any(a.startswith("estrutural:")
                        and '"op": "mover"' in a
                        for _r, a in problema.get("consertos") or []))


def _alvos_dominio(texto, problema, problemas, versao_validacao=None,
                   versao_destino="4.03.00"):
    """Ocorrências do mesmo campo com o mesmo tipo de problema de valor.

    Junta, para o botão 'Preencher para todos', as ocorrências existentes
    vazias/erradas e as linhas faltantes do campo (ex.: regime faltando
    numa guia, vazio noutra e inválido numa terceira). Campo opcional
    vazio (aviso) só entra quando o erro selecionado é esse aviso, para
    não preencher opcional que ele não pediu. Se o selecionado está fora
    de sequência, essas ocorrências também entram: preencher para todos
    preenche e move cada uma para a posição certa.
    """
    campo = (problema or {}).get("campo")
    alvos = {"campo": campo, "existentes": set(), "faltantes": [],
             "faltantes_regime": 0, "sequencia": set(), "total": 0}
    if not campo:
        return alvos
    if campo == "versaoPadrao" and problema.get("acao") == "inserir_versao":
        alvos["faltantes"] = [problema]
        alvos["total"] = 1
        return alvos
    try:
        root = ET.fromstring(texto.encode("iso-8859-1", "replace"))
    except ET.ParseError:
        if problema.get("ocorrencia") is not None:
            alvos["existentes"] = {problema["ocorrencia"]}
            alvos["total"] = 1
        return alvos
    versao = _versao_validando_texto(texto, versao_validacao, versao_destino)
    if campo in DOMINIOS:
        validos = set(DOMINIOS[campo]["valores"])
    else:
        validos = {c for c, _d in problema.get("dominio_valores") or []}
    for i, e in enumerate(find_all(root, campo)):
        valor = (e.text or "").strip()
        if not valor or valor == "PREENCHER":
            if (campo in CAMPOS_OBRIGATORIOS
                    or problema.get("nivel") == "aviso"
                    or problema.get("ocorrencia") == i):
                alvos["existentes"].add(i)
        elif versao.startswith("4.") and valor in \
                MAPEAMENTOS_CODIGO_4X.get(campo, {}):
            alvos["existentes"].add(i)
        elif validos and valor not in validos:
            alvos["existentes"].add(i)
    vistos_faltantes = set()
    for pr in problemas or []:
        if pr.get("campo") != campo:
            continue
        if pr.get("acao") == "inserir_regime" and campo == "regimeAtendimento":
            alvos["faltantes_regime"] = sum(
                1 for da in find_all(root, "dadosAtendimento")
                if not any(local(f.tag) == "regimeAtendimento" for f in da))
        acao_dom = pr.get("dominio_acao") or ""
        if acao_dom.startswith("estrutural:"):
            try:
                dados_acao = json.loads(acao_dom.split(":", 1)[1])
            except ValueError:
                dados_acao = {}
            if dados_acao.get("op") == "inserir" and \
                    dados_acao.get("campo") == campo:
                chave = (dados_acao.get("pai"),
                         dados_acao.get("pai_ocorrencia"))
                if chave not in vistos_faltantes:
                    vistos_faltantes.add(chave)
                    alvos["faltantes"].append(pr)
    if _fora_de_sequencia(problema):
        for pr in problemas or []:
            if pr.get("campo") == campo and _fora_de_sequencia(pr) \
                    and pr.get("ocorrencia") is not None:
                alvos["sequencia"].add(pr["ocorrencia"])
    alvos["total"] = (len(alvos["existentes"] | alvos["sequencia"])
                      + len(alvos["faltantes"])
                      + alvos["faltantes_regime"])
    if not alvos["total"] and problema.get("ocorrencia") is not None:
        alvos["existentes"] = {problema["ocorrencia"]}
        alvos["total"] = 1
    return alvos


def contar_ocorrencias_dominio(texto, problema, problemas,
                               versao_validacao=None,
                               versao_destino="4.03.00"):
    """Quantas ocorrências o 'Preencher para todos' vai atingir."""
    return _alvos_dominio(texto, problema, problemas, versao_validacao,
                          versao_destino)["total"]


def aplicar_valor_dominio_todos(texto, problema, valor, problemas=None,
                                versao_destino="4.03.00",
                                versao_validacao=None):
    """Aplica o valor escolhido a todas as ocorrências problemáticas do
    campo: insere a linha onde falta, preenche onde está vazia/errada e,
    se o selecionado está fora de sequência, move cada uma para a
    posição certa. Reanalisa a cada conserto para os índices de
    ocorrência continuarem certos. Retorna (texto, aplicados, descrição);
    o hash é recalculado por último."""
    campo = (problema or {}).get("campo")
    if not campo:
        return texto, 0, "Selecione um erro de campo com tabela de domínio."
    if campo == "versaoPadrao" and problema.get("acao") == "inserir_versao":
        novo, descricao = aplicar_acao(
            texto, f"inserir_versao_valor:{valor}", versao_destino)
        return novo, 1, descricao
    novo = texto
    aplicados = 0
    for _ in range(1000):
        novo, _resumo, probs = analisar_com_normalizacao(
            novo, versao_destino, versao_validacao=versao_validacao)
        alvos = _alvos_dominio(novo, problema, probs, versao_validacao,
                               versao_destino)
        if alvos["sequencia"]:
            ocorrencia = min(alvos["sequencia"])
            pr_seq = next(pr for pr in probs
                          if pr.get("campo") == campo
                          and pr.get("ocorrencia") == ocorrencia
                          and _fora_de_sequencia(pr))
            mover = next(a for _r, a in pr_seq["consertos"]
                         if a.startswith("estrutural:")
                         and '"op": "mover"' in a)
            depois, _d = aplicar_acao(
                novo, f"preencher_campo:{campo}:{ocorrencia}:{valor}",
                versao_destino)
            depois, _d = aplicar_acao(depois, mover, versao_destino)
        elif alvos["faltantes"]:
            acao = alvos["faltantes"][0]["dominio_acao"].replace(
                "{valor}", valor)
            depois, _d = aplicar_acao(novo, acao, versao_destino)
        elif alvos["faltantes_regime"]:
            depois, _d = aplicar_acao(
                novo, f"inserir_regime_um_valor:{valor}", versao_destino)
        elif alvos["existentes"]:
            ocorrencia = min(alvos["existentes"])
            depois, _d = aplicar_acao(
                novo, f"preencher_campo:{campo}:{ocorrencia}:{valor}",
                versao_destino)
        else:
            break
        if depois == novo:
            break
        novo = depois
        aplicados += 1
    if not aplicados:
        return texto, 0, (f"Nenhuma ocorrência de {campo} para preencher "
                          "(já corrigido?).")
    novo, h = _recalcular_hash_texto(novo)
    descricao_valor = DOMINIOS.get(campo, {}).get("valores", {}).get(
        valor, "")
    return novo, aplicados, (
        f"{campo} preenchido com {valor}"
        + (f" ({descricao_valor})" if descricao_valor else "")
        + f" em {aplicados} ocorrência(s). Hash recalculado: {h}")


def ler_arquivo(caminho):
    """Lê .xml ou .zip (usa o primeiro XML do zip). Retorna (texto, nome)."""
    if caminho.lower().endswith(".zip"):
        with zipfile.ZipFile(caminho) as z:
            xmls = [n for n in z.namelist() if n.lower().endswith(".xml")]
            if not xmls:
                raise ValueError("Nenhum XML encontrado dentro do zip.")
            dados = z.read(xmls[0])
            nome = os.path.basename(xmls[0])
            if len(xmls) > 1:
                nome += f" (1 de {len(xmls)} XMLs do zip)"
    else:
        with open(caminho, "rb") as f:
            dados = f.read()
        nome = os.path.basename(caminho)
    return dados.decode("iso-8859-1", "replace"), nome


# ---------------------------------------------------------------- janela ----
def gerar_pdf_guias(texto, caminho, indice=None):
    """PDF nos modelos oficiais de impressão TISS (ANS): campos
    numerados em caixas, como nos exemplos enviados por Elvis —
    Guia de Consulta, SP/SADT, Anexo de Outras Despesas e Guia de
    Honorários (honorário individual), todos em A4 deitada."""
    root = ET.fromstring(texto.encode("iso-8859-1", "replace"))
    registro_ans = texto_de(root, "registroANS") or ""
    guias = [e for e in root.iter() if local(e.tag) in TIPOS_GUIA]

    def bloco(guia, *nomes):
        for nome in nomes:
            achado = _filho(guia, nome)
            if achado is not None:
                return achado
            achado = next((e for e in guia.iter()
                           if local(e.tag) == nome), None)
            if achado is not None:
                return achado
        return None

    def v(escopo, *nomes):
        if escopo is None:
            return ""
        for nome in nomes:
            valor = texto_de(escopo, nome)
            if valor:
                return valor
        return ""

    def data_br(valor):
        m = re.fullmatch(r"(\d{4})-(\d{2})-(\d{2})", valor or "")
        return f"{m.group(3)}/{m.group(2)}/{m.group(1)}" if m else (valor or "")

    def moeda(valor):
        try:
            return f"{Decimal(valor):,.2f}".replace(",", "X").replace(
                ".", ",").replace("X", ".")
        except Exception:
            return valor or ""

    def numero(valor, casas=2):
        try:
            return f"{Decimal(valor):,.{casas}f}".replace(",", "X").replace(
                ".", ",").replace("X", ".")
        except Exception:
            return valor or ""

    def dois(valor):
        return valor.zfill(2) if (valor or "").isdigit() and len(valor) == 1 else (valor or "")

    paginas = []

    class Pagina:
        def __init__(self, largura=842, altura=595):
            self.largura, self.altura = largura, altura
            self.cmds = ["0.6 w"]
        def texto(self, x, y, s, tamanho=8, negrito=False):
            esc = (s or "").replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")
            fonte = "F2" if negrito else "F1"
            self.cmds.append(
                f"BT /{fonte} {tamanho} Tf {x} {y} Td ({esc}) Tj ET")
        def caixa(self, x, y, w, h, rotulo, valor="", rotulo_tam=6.5):
            self.cmds.append(f"{x} {y} {w} {h} re S")
            self.texto(x + 3, y + h - 9, rotulo, rotulo_tam)
            if valor:
                self.texto(x + 3, y + 4, str(valor)[:max(1, int(w / 4.6))], 8.5)
        def secao(self, x, y, w, rotulo):
            self.cmds.append(f"0.9 g {x} {y} {w} 13 re f 0 g {x} {y} {w} 13 re S")
            self.texto(x + 3, y + 4, rotulo, 8, True)
        def grade(self, x, y, colunas, linhas, altura_linha=16):
            """colunas: [(largura, rótulo)]; linhas: listas de valores."""
            cx = x
            for w, rotulo in colunas:
                self.caixa(cx, y, w, 18, rotulo, rotulo_tam=5.8)
                cx += w
            ly = y
            for linha in linhas:
                ly -= altura_linha
                cx = x
                for (w, _), valor in zip(colunas, linha):
                    self.cmds.append(f"{cx} {ly} {w} {altura_linha} re S")
                    if valor:
                        self.texto(cx + 3, ly + 5,
                                   str(valor)[:max(1, int(w / 4.4))], 7.5)
                    cx += w
            return ly

    def cabecalho(pg, titulo, guia, campo3=None):
        pg.texto(20, 565, titulo, 13, True)
        pg.caixa(682, 548, 140, 28, "2 - Nº Guia no Prestador",
                 v(guia, "numeroGuiaPrestador"))
        pg.caixa(20, 518, 160, 28, "1 - Registro ANS", registro_ans)
        if campo3:
            rotulo, valor, x, w = campo3
            pg.caixa(x, 518, w, 28, rotulo, valor)

    def beneficiario(pg, guia, y, campos):
        pg.secao(20, y, 802, "Dados do Beneficiário")
        ben = bloco(guia, "dadosBeneficiario")
        x = 20
        for w, rotulo, valor in campos(ben):
            pg.caixa(x, y - 30, w, 27, rotulo, valor)
            x += w

    def totais_de(guia):
        vt = _filho(guia, "valorTotal")
        return {local(f.tag): (f.text or "").strip()
                for f in vt} if vt is not None else {}

    def linha_procedimento(pr, com_seq=None):
        proc = bloco(pr, "procedimento") or pr
        valores = [
            data_br(v(pr, "dataExecucao")),
            v(pr, "horaInicial"), v(pr, "horaFinal"),
            dois(v(proc, "codigoTabela")),
            v(proc, "codigoProcedimento"),
            v(proc, "descricaoProcedimento"),
            numero(v(pr, "quantidadeExecutada")),
            v(pr, "viaAcesso"),
            v(pr, "tecnicaUtilizada"),
            numero(v(pr, "reducaoAcrescimo")),
            moeda(v(pr, "valorUnitario")),
            moeda(v(pr, "valorTotal")),
        ]
        if com_seq is not None:
            valores[0] = f"{com_seq:02d} - {valores[0]}"
        return valores

    COLS_PROC = [(82, "Data"), (52, "Hora Inicial"), (52, "Hora Final"),
                 (42, "Tabela"), (82, "Código"), (200, "Descrição"),
                 (42, "Qtde."), (32, "Via"), (32, "Téc."),
                 (62, "Fator Red./Acresc."), (62, "Valor Unitário (R$)"),
                 (62, "Valor Total (R$)")]
    assert sum(w for w, _ in COLS_PROC) == 802

    def cols_proc(inicio):
        return [(w, f"{inicio + i} - {r}") for i, (w, r) in enumerate(COLS_PROC)]

    def equipe(pg, guia, y, inicio):
        pg.secao(20, y, 802, "Identificação do(s) Profissional(is) Executante(s)")
        membros = [e for e in guia.iter()
                   if local(e.tag) in ("identificacaoEquipe", "profissionalExecutante",
                                       "membroEquipe")]
        # profissionalExecutante da consulta não é equipe de SP/SADT/honorário
        linhas = []
        for i, m in enumerate(membros[:3], 1):
            linhas.append([
                v(m, "sequencialItem") or f"{i:02d}",
                dois(v(m, "grauPart")),
                v(m, "codigoPrestadorNaOperadora", "cpfContratado"),
                v(m, "nomeProfissional"),
                dois(v(m, "conselhoProfissional")),
                v(m, "numeroConselhoProfissional"),
                v(m, "UF"),
                v(m, "CBOS", "codigoCBOS"),
            ])
        colunas = [(62, "Seq. Ref"), (62, "Grau Part."),
                   (140, "Código na Operadora/CPF"), (232, "Nome do Profissional"),
                   (92, "Conselho Profissional"), (102, "Número no Conselho"),
                   (42, "UF"), (60, "Código CBO")]
        colunas = [(w, f"{inicio + i} - {r}") for i, (w, r) in enumerate(colunas)]
        return pg.grade(20, y - 21, colunas, linhas or [[""] * 8], 13)

    if indice is not None:
        guias = guias[indice:indice + 1]
    for guia in guias:
        tipo = local(guia.tag)
        ben = bloco(guia, "dadosBeneficiario")
        contratado_exec = bloco(guia, "contratadoExecutante")
        totais = totais_de(guia)

        if tipo == "guiaConsulta":
            pg = Pagina()
            cabecalho(pg, "GUIA DE CONSULTA", guia,
                      ("3 - Número da Guia Atribuído pela Operadora",
                       v(guia, "numeroGuiaOperadora"), 180, 502))
            beneficiario(pg, guia, 502, lambda b: [
                (260, "4 - Número da Carteira", v(b, "numeroCarteira")),
                (170, "5 - Validade da Carteira", data_br(v(b, "validadeCarteira"))),
                (372, "6 - Atendimento a RN (Sim ou Não)", v(b, "atendimentoRN")),
            ])
            pg.caixa(20, 442, 532, 27, "7 - Nome", v(ben, "nomeBeneficiario"))
            pg.caixa(552, 442, 270, 27, "8 - Cartão Nacional de Saúde",
                     v(ben, "numeroCNS"))
            pg.secao(20, 426, 802, "Dados do Contratado")
            pg.caixa(20, 396, 220, 27, "9 - Código na Operadora",
                     v(contratado_exec, "codigoPrestadorNaOperadora"))
            pg.caixa(240, 396, 402, 27, "10 - Nome do Contratado",
                     v(contratado_exec, "nomeContratado"))
            pg.caixa(642, 396, 180, 27, "11 - Código CNES",
                     v(contratado_exec, "CNES", "codigoCNES"))
            prof = bloco(guia, "profissionalExecutante")
            pg.caixa(20, 366, 322, 27, "12 - Nome do Profissional Executante",
                     v(prof, "nomeProfissional"))
            pg.caixa(342, 366, 110, 27, "13 - Conselho Profissional",
                     dois(v(prof, "conselhoProfissional")))
            pg.caixa(452, 366, 150, 27, "14 - Número no Conselho",
                     v(prof, "numeroConselhoProfissional"))
            pg.caixa(602, 366, 70, 27, "15 - UF", v(prof, "UF"))
            pg.caixa(672, 366, 150, 27, "16 - Código CBO",
                     v(prof, "CBOS", "codigoCBOS"))
            pg.secao(20, 350, 802, "Dados do Atendimento / Procedimento Realizado")
            pg.caixa(20, 320, 802, 27,
                     "17 - Indicação de Acidente (acidente ou doença relacionada)",
                     v(guia, "indicacaoAcidente"))
            proc = bloco(guia, "procedimento")
            atend = bloco(guia, "dadosAtendimento")
            pg.caixa(20, 290, 180, 27, "18 - Data do Atendimento",
                     data_br(v(atend, "dataAtendimento") or v(guia, "dataAtendimento")))
            pg.caixa(200, 290, 150, 27, "19 - Tipo de Consulta",
                     v(atend, "tipoConsulta") or v(guia, "tipoConsulta"))
            pg.caixa(350, 290, 110, 27, "20 - Tabela",
                     dois(v(proc, "codigoTabela")))
            pg.caixa(460, 290, 182, 27, "21 - Código do Procedimento",
                     v(proc, "codigoProcedimento"))
            pg.caixa(642, 290, 180, 27, "22 - Valor do Procedimento",
                     moeda(v(proc, "valorProcedimento", "valorTotal")))
            pg.caixa(20, 232, 802, 55, "23 - Observação / Justificativa",
                     v(guia, "observacao"))
            pg.caixa(20, 180, 398, 48, "24 - Assinatura do Profissional Executante")
            pg.caixa(424, 180, 398, 48,
                     "25 - Assinatura do Beneficiário ou Responsável")
            paginas.append(pg)
            continue

        if tipo == "guiaHonorarios":
            pg = Pagina()
            pg.texto(20, 565, "GUIA DE HONORÁRIOS", 13, True)
            pg.texto(20, 552, "(Somente para pacientes internados)", 8)
            pg.caixa(682, 548, 140, 28, "2 - Nº Guia no Prestador",
                     v(guia, "numeroGuiaPrestador"))
            pg.caixa(20, 518, 140, 28, "1 - Registro ANS", registro_ans)
            pg.caixa(160, 518, 240, 28, "3 - Nº Guia de Solicitação de Internação",
                     v(guia, "numeroGuiaSolicitacaoInternacao", "guiaPrincipal",
                       "numeroGuiaPrincipal"))
            pg.caixa(400, 518, 140, 28, "4 - Senha", v(guia, "senha"))
            pg.caixa(540, 518, 142, 28,
                     "5 - Número da Guia Atribuído pela Operadora",
                     v(guia, "numeroGuiaOperadora"))
            beneficiario(pg, guia, 502, lambda b: [
                (280, "6 - Número da Carteira", v(b, "numeroCarteira")),
                (372, "7 - Nome", v(b, "nomeBeneficiario")),
                (150, "8 - Atendimento a RN", v(b, "atendimentoRN")),
            ])
            local_at = bloco(guia, "localAtendimento", "contratadoLocal")
            pg.secao(20, 456, 802, "Dados do Contratado (onde foi executado o procedimento)")
            pg.caixa(20, 426, 220, 27, "9 - Código na Operadora",
                     v(local_at, "codigoPrestadorNaOperadora"))
            pg.caixa(240, 426, 402, 27, "10 - Nome do Hospital/Local",
                     v(local_at, "nomeContratado"))
            pg.caixa(642, 426, 180, 27, "11 - Código CNES",
                     v(local_at, "CNES", "codigoCNES"))
            pg.secao(20, 410, 802, "Dados do Contratado Executante")
            pg.caixa(20, 380, 220, 27, "12 - Código na Operadora",
                     v(contratado_exec, "codigoPrestadorNaOperadora"))
            pg.caixa(240, 380, 402, 27, "13 - Nome do Contratado",
                     v(contratado_exec, "nomeContratado"))
            pg.caixa(642, 380, 180, 27, "14 - Código CNES",
                     v(contratado_exec, "CNES", "codigoCNES"))
            intern = bloco(guia, "dadosInternacao")
            pg.secao(20, 364, 802, "Dados da Internação")
            pg.caixa(20, 334, 401, 27, "15 - Data do Início do Faturamento",
                     data_br(v(intern, "dataInicioFaturamento")))
            pg.caixa(421, 334, 401, 27, "16 - Data do Fim do Faturamento",
                     data_br(v(intern, "dataFimFaturamento")))
            pg.secao(20, 318, 802, "Procedimentos Realizados")
            procs = [e for e in guia.iter()
                     if local(e.tag) == "procedimentoExecutado"]
            linhas = [linha_procedimento(pr, i)
                      for i, pr in enumerate(procs[:4], 1)]
            y = pg.grade(20, 293, cols_proc(17), linhas or [[""] * 12], 15)
            y = equipe(pg, guia, y - 16, 29)
            pg.caixa(20, y - 58, 562, 55, "37 - Observação / Justificativa",
                     v(guia, "observacao"))
            pg.caixa(582, y - 58, 240, 55, "38 - Valor Total dos Honorários (R$)",
                     moeda(v(guia, "valorTotalHonorario", "valorTotalGeral") or
                           totais.get("valorTotalGeral", "")))
            pg.caixa(20, y - 110, 260, 48, "39 - Data de Emissão",
                     data_br(v(guia, "dataEmissaoGuia")))
            pg.caixa(280, y - 110, 542, 48,
                     "40 - Assinatura do Profissional Executante")
            paginas.append(pg)
            continue

        # SP/SADT (e, provisoriamente, internação/prorrogação no mesmo desenho)
        pg = Pagina()
        titulo = ("GUIA DE SERVIÇO PROFISSIONAL / SERVIÇO AUXILIAR DE "
                  "DIAGNÓSTICO E TERAPIA - SP/SADT"
                  if tipo == "guiaSP-SADT" else TIPOS_GUIA[tipo].upper())
        pg.texto(20, 568, titulo, 10, True)
        pg.caixa(682, 548, 140, 28, "2 - Nº Guia no Prestador",
                 v(guia, "numeroGuiaPrestador"))
        pg.caixa(20, 518, 140, 28, "1 - Registro ANS", registro_ans)
        pg.caixa(160, 518, 240, 28, "3 - Número da Guia Principal",
                 v(guia, "guiaPrincipal", "numeroGuiaPrincipal"))
        autoriz = bloco(guia, "dadosAutorizacao")
        pg.caixa(20, 490, 140, 25, "4 - Data da Autorização",
                 data_br(v(autoriz, "dataAutorizacao")))
        pg.caixa(160, 490, 180, 25, "5 - Senha", v(autoriz, "senha"))
        pg.caixa(340, 490, 180, 25, "6 - Data de Validade da Senha",
                 data_br(v(autoriz, "dataValidadeSenha", "validadeSenha")))
        pg.caixa(520, 490, 302, 25,
                 "7 - Número da Guia Atribuído pela Operadora",
                 v(guia, "numeroGuiaOperadora"))
        beneficiario(pg, guia, 474, lambda b: [
            (220, "8 - Número da Carteira", v(b, "numeroCarteira")),
            (140, "9 - Validade da Carteira", data_br(v(b, "validadeCarteira"))),
            (202, "10 - Nome", v(b, "nomeBeneficiario")),
            (150, "11 - Cartão Nacional de Saúde", v(b, "numeroCNS")),
            (90, "12 - Atendimento a RN", v(b, "atendimentoRN")),
        ])
        solicitante = bloco(guia, "contratadoSolicitante")
        prof_sol = bloco(guia, "profissionalSolicitante")
        pg.secao(20, 428, 802, "Dados do Solicitante")
        pg.caixa(20, 401, 220, 24, "13 - Código na Operadora",
                 v(solicitante, "codigoPrestadorNaOperadora"))
        pg.caixa(240, 401, 582, 24, "14 - Nome do Contratado",
                 v(solicitante, "nomeContratadoSolicitante", "nomeContratado"))
        pg.caixa(20, 374, 262, 24, "15 - Nome do Profissional Solicitante",
                 v(prof_sol, "nomeProfissional"))
        pg.caixa(282, 374, 110, 24, "16 - Conselho Profissional",
                 dois(v(prof_sol, "conselhoProfissional")))
        pg.caixa(392, 374, 140, 24, "17 - Número no Conselho",
                 v(prof_sol, "numeroConselhoProfissional"))
        pg.caixa(532, 374, 60, 24, "18 - UF", v(prof_sol, "UF"))
        pg.caixa(592, 374, 100, 24, "19 - Código CBO",
                 v(prof_sol, "CBOS", "codigoCBOS"))
        pg.caixa(692, 374, 130, 24, "20 - Assinatura do Profissional Solicitante")
        solicitacao = bloco(guia, "dadosSolicitacao")
        pg.secao(20, 358, 802,
                 "Dados da Solicitação / Procedimentos ou Itens Assistenciais Solicitados")
        pg.caixa(20, 331, 150, 24, "21 - Caráter do Atendimento",
                 v(solicitacao, "caraterAtendimento"))
        pg.caixa(170, 331, 150, 24, "22 - Data da Solicitação",
                 data_br(v(solicitacao, "dataSolicitacao")))
        pg.caixa(320, 331, 502, 24, "23 - Indicação Clínica",
                 v(solicitacao, "indicacaoClinica"))
        solicitados = [e for e in guia.iter()
                       if local(e.tag) == "procedimentoSolicitado"]
        executados = [e for e in guia.iter()
                      if local(e.tag) == "procedimentoExecutado"]
        linhas_sol = []
        for pr in (solicitados or executados)[:2]:
            proc = bloco(pr, "procedimento") or pr
            linhas_sol.append([
                dois(v(proc, "codigoTabela")), v(proc, "codigoProcedimento"),
                v(proc, "descricaoProcedimento"),
                numero(v(pr, "quantidadeSolicitada", "quantidadeExecutada")),
                numero(v(pr, "quantidadeAutorizada")),
            ])
        y = pg.grade(20, 306, [(90, "24 - Tabela"),
                               (150, "25 - Código do Procedimento"),
                               (342, "26 - Descrição"),
                               (110, "27 - Qtde. Solic."),
                               (110, "28 - Qtde. Aut.")],
                     linhas_sol or [[""] * 5], 13)
        pg.secao(20, y - 16, 802, "Dados do Contratado Executante")
        pg.caixa(20, y - 43, 220, 24, "29 - Código na Operadora",
                 v(contratado_exec, "codigoPrestadorNaOperadora"))
        pg.caixa(240, y - 43, 402, 24, "30 - Nome do Contratado",
                 v(contratado_exec, "nomeContratado"))
        pg.caixa(642, y - 43, 180, 24, "31 - Código CNES",
                 v(contratado_exec, "CNES", "codigoCNES"))
        atend = bloco(guia, "dadosAtendimento")
        pg.secao(20, y - 59, 802, "Dados do Atendimento")
        pg.caixa(20, y - 86, 180, 24, "32 - Tipo de Atendimento",
                 dois(v(atend, "tipoAtendimento")))
        pg.caixa(200, y - 86, 262, 24,
                 "33 - Indicação de Acidente (acidente ou doença relacionada)",
                 v(atend, "indicacaoAcidente"))
        pg.caixa(462, y - 86, 150, 24, "34 - Tipo de Consulta",
                 v(atend, "tipoConsulta"))
        pg.caixa(612, y - 86, 210, 24,
                 "35 - Motivo de Encerramento do Atendimento",
                 v(atend, "motivoEncerramento"))
        pg.secao(20, y - 102, 802,
                 "Dados da Execução / Procedimentos e Exames Realizados")
        linhas_exec = [linha_procedimento(pr, i)
                       for i, pr in enumerate(executados[:3], 1)]
        y2 = pg.grade(20, y - 127, cols_proc(36),
                      linhas_exec or [[""] * 12], 13)
        y3 = equipe(pg, guia, y2 - 16, 48)
        pg.caixa(20, y3 - 29, 398, 26,
                 "56 - Data de Realização de Procedimentos em Série")
        pg.caixa(418, y3 - 29, 404, 26,
                 "57 - Assinatura do Beneficiário ou Responsável")
        pg.caixa(20, y3 - 52, 802, 20, "58 - Observação / Justificativa",
                 v(guia, "observacao"))
        y4 = y3 - 82
        for i, (rotulo, campo) in enumerate([
                ("59 - Total de Procedimentos (R$)", "valorProcedimentos"),
                ("60 - Total de Taxas e Aluguéis (R$)", "valorTaxasAlugueis"),
                ("61 - Total de Materiais (R$)", "valorMateriais"),
                ("62 - Total de OPME (R$)", "valorOPME"),
                ("63 - Total de Medicamentos (R$)", "valorMedicamentos"),
                ("64 - Total de Gases Medicinais (R$)", "valorGasesMedicinais"),
                ("65 - Total Geral (R$)", "valorTotalGeral")]):
            pg.caixa(20 + i * 115, y4, 112, 26, rotulo,
                     moeda(totais.get(campo, "")))
        pg.caixa(20, y4 - 32, 265, 28,
                 "66 - Assinatura do Responsável pela Autorização")
        pg.caixa(288, y4 - 32, 265, 28,
                 "67 - Assinatura do Beneficiário ou Responsável")
        pg.caixa(557, y4 - 32, 265, 28, "68 - Assinatura do Contratado")
        paginas.append(pg)

        despesas = [e for e in guia.iter() if local(e.tag) == "despesa"]
        if despesas:
            pg = Pagina()
            pg.texto(330, 565, "ANEXO DE OUTRAS DESPESAS", 14, True)
            pg.texto(300, 550, "(para Guia de SP/SADT e Resumo de Internação)", 9)
            pg.caixa(20, 514, 200, 28, "1 - Registro ANS", registro_ans)
            pg.caixa(220, 514, 602, 28, "2 - Número da Guia Referenciada",
                     v(guia, "numeroGuiaPrestador"))
            pg.secao(20, 498, 802, "Dados do Contratado Executante")
            pg.caixa(20, 468, 220, 27, "3 - Código na Operadora",
                     v(contratado_exec, "codigoPrestadorNaOperadora"))
            pg.caixa(240, 468, 402, 27, "4 - Nome do Contratado",
                     v(contratado_exec, "nomeContratado"))
            pg.caixa(642, 468, 180, 27, "5 - Código CNES",
                     v(contratado_exec, "CNES", "codigoCNES"))
            pg.secao(20, 452, 802, "Despesas Realizadas")
            colunas = [(52, "6 - CD"), (82, "7 - Data"),
                       (102, "8 - Hora Inicial / 9 - Hora Final"),
                       (52, "10 - Tabela"), (92, "11 - Código do Item"),
                       (52, "12 - Qtde."), (72, "13 - Unidade de Medida"),
                       (72, "14 - Fator Red./Acresc."),
                       (72, "15 - Valor Unitário (R$)"),
                       (72, "16 - Valor Total (R$)"),
                       (82, "19 - Nº Aut. Funcionamento")]
            linhas = []
            for i, d in enumerate(despesas[:8], 1):
                proc = bloco(d, "procedimento") or d
                linhas.append([
                    f"{i:02d} - {dois(v(d, 'codigoDespesa'))}",
                    data_br(v(d, "dataExecucao")),
                    " a ".join(x for x in [v(d, "horaInicial"),
                                           v(d, "horaFinal")] if x),
                    dois(v(proc, "codigoTabela")),
                    v(proc, "codigoProcedimento"),
                    numero(v(d, "quantidadeExecutada")),
                    v(d, "unidadeMedida"),
                    numero(v(d, "reducaoAcrescimo")),
                    moeda(v(d, "valorUnitario")),
                    moeda(v(d, "valorTotal")),
                    v(d, "numeroAutorizacaoFuncionamento"),
                ])
            y = pg.grade(20, 426, colunas, linhas, 26)
            # grade() escreve embaixo; nas despesas o valor vai em cima
            # e a linha 17/18/20 embaixo — redesenha cobrindo com branco
            pg.cmds.append("1 g 20 %d 802 %d re f 0 g" % (y, 426 - y))
            ly = 426
            for linha in linhas:
                ly -= 26
                cx = 20
                for (w, _), valor in zip(colunas, linha):
                    pg.cmds.append(f"{cx} {ly} {w} 26 re S")
                    if valor:
                        pg.texto(cx + 3, ly + 16,
                                 str(valor)[:max(1, int(w / 4.4))], 7.5)
                    cx += w
            # segunda linha de cada despesa: 17, 18 e 20, como no exemplo
            ly = 426
            for d in despesas[:8]:
                ly -= 26
                proc = bloco(d, "procedimento") or d
                detalhe = "   ".join(x for x in [
                    f"17 - Registro ANVISA: {v(d, 'registroANVISA')}"
                    if v(d, "registroANVISA") else "",
                    f"18 - Referência do material no fabricante: "
                    f"{v(d, 'codigoRefFabricante')}"
                    if v(d, "codigoRefFabricante") else "",
                    f"20 - Descrição: {v(proc, 'descricaoProcedimento')}"
                    if v(proc, "descricaoProcedimento") else "",
                ] if x)
                if detalhe:
                    pg.texto(72, ly + 4, detalhe[:150], 7.5)
            y = 92
            for i, (rotulo, campo) in enumerate([
                    ("21 - Total de Gases Medicinais (R$)", "valorGasesMedicinais"),
                    ("22 - Total de Medicamentos (R$)", "valorMedicamentos"),
                    ("23 - Total de Materiais (R$)", "valorMateriais"),
                    ("24 - Total de OPME (R$)", "valorOPME"),
                    ("25 - Total de Taxas e Aluguéis (R$)", "valorTaxasAlugueis"),
                    ("26 - Total de Diárias (R$)", "valorDiarias"),
                    ("27 - Total Geral (R$)", "valorTotalGeral")]):
                pg.caixa(20 + i * 115, y, 112, 30, rotulo,
                         moeda(totais.get(campo, "")))
            paginas.append(pg)

    objetos = []
    def obj(conteudo):
        objetos.append(conteudo if isinstance(conteudo, bytes)
                       else conteudo.encode("iso-8859-1", "replace"))
        return len(objetos)
    fonte = obj("<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica "
                "/Encoding /WinAnsiEncoding >>")
    fonte_negrito = obj(
        "<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica-Bold "
        "/Encoding /WinAnsiEncoding >>")
    paginas_ids = []
    for pg in paginas:
        dados = "\n".join(pg.cmds).encode("iso-8859-1", "replace")
        conteudo = obj(b"<< /Length " + str(len(dados)).encode() +
                       b" >>\nstream\n" + dados + b"\nendstream")
        paginas_ids.append(obj(
            f"<< /Type /Page /Parent 0 0 R "
            f"/MediaBox [0 0 {pg.largura} {pg.altura}] "
            f"/Contents {conteudo} 0 R /Resources << /Font "
            f"<< /F1 {fonte} 0 R /F2 {fonte_negrito} 0 R >> >> >>"))
    kids = " ".join(f"{i} 0 R" for i in paginas_ids)
    paginas_obj = obj(
        f"<< /Type /Pages /Kids [{kids}] /Count {len(paginas_ids)} >>")
    for i in paginas_ids:
        objetos[i - 1] = objetos[i - 1].replace(
            b"/Parent 0 0 R", f"/Parent {paginas_obj} 0 R".encode())
    catalogo = obj(f"<< /Type /Catalog /Pages {paginas_obj} 0 R >>")
    saida = bytearray(b"%PDF-1.4\n")
    offsets = []
    for i, conteudo in enumerate(objetos, 1):
        offsets.append(len(saida))
        saida += f"{i} 0 obj\n".encode() + conteudo + b"\nendobj\n"
    xref = len(saida)
    saida += f"xref\n0 {len(objetos) + 1}\n0000000000 65535 f \n".encode()
    for off in offsets:
        saida += f"{off:010d} 00000 n \n".encode()
    saida += (f"trailer\n<< /Size {len(objetos) + 1} /Root {catalogo} 0 R >>\n"
              f"startxref\n{xref}\n%%EOF").encode()
    with open(caminho, "wb") as f:
        f.write(saida)
    return len(paginas)


def gerar_pdf_lista_guias(texto, caminho, nome_arquivo=""):
    """Lista de guias/pacientes do lote, como a tela Lista de guias:
    ordem, tipo, número, valor, carteira e beneficiário, com total."""
    root = ET.fromstring(texto.encode("iso-8859-1", "replace"))
    guias = [e for e in root.iter() if local(e.tag) in TIPOS_GUIA]
    linhas, total = [], 0.0
    for i, guia in enumerate(guias, 1):
        valor_txt = texto_de(guia, "valorTotalGeral") or \
            texto_de(guia, "valorProcedimento") or ""
        try:
            total += float(valor_txt.replace(",", "."))
        except ValueError:
            pass
        linhas.append([
            str(i), TIPOS_GUIA[local(guia.tag)],
            texto_de(guia, "numeroGuiaPrestador") or "",
            valor_txt, texto_de(guia, "numeroCarteira") or "",
            texto_de(guia, "nomeBeneficiario") or
            "(indisponível a partir do TISS 4.00.00)"])
    paginas_cmds = []
    por_pagina = 32
    for ini in range(0, max(1, len(linhas)), por_pagina):
        cmds = ["0.6 w"]
        def txt(x, y, s, tam=8, neg=False):
            esc = str(s).replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")
            cmds.append(f"BT /{'F2' if neg else 'F1'} {tam} Tf {x} {y} Td ({esc}) Tj ET")
        txt(20, 565, f"Lista de guias — {nome_arquivo}", 13, True)
        colunas = [(45, "Ordem"), (110, "Tipo de guia"), (130, "Número da guia"),
                   (90, "Valor total"), (170, "Número da carteira"),
                   (257, "Beneficiário")]
        y = 535
        x = 20
        for w, rotulo in colunas:
            cmds.append(f"0.9 g {x} {y} {w} 18 re f 0 g {x} {y} {w} 18 re S")
            txt(x + 3, y + 6, rotulo, 8, True)
            x += w
        for linha in linhas[ini:ini + por_pagina]:
            y -= 15
            x = 20
            for (w, _), valor in zip(colunas, linha):
                cmds.append(f"{x} {y} {w} 15 re S")
                txt(x + 3, y + 4, str(valor)[:max(1, int(w / 4.4))], 7.5)
                x += w
        if ini + por_pagina >= len(linhas):
            txt(20, y - 24, f"{len(guias)} guia(s) · total R$ "
                f"{total:,.2f}".replace(",", "X").replace(".", ",").replace("X", "."),
                11, True)
        paginas_cmds.append(cmds)
    objetos = []
    def obj(conteudo):
        objetos.append(conteudo if isinstance(conteudo, bytes)
                       else conteudo.encode("iso-8859-1", "replace"))
        return len(objetos)
    fonte = obj("<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica "
                "/Encoding /WinAnsiEncoding >>")
    fonte_n = obj("<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica-Bold "
                  "/Encoding /WinAnsiEncoding >>")
    ids = []
    for cmds in paginas_cmds:
        dados = "\n".join(cmds).encode("iso-8859-1", "replace")
        conteudo = obj(b"<< /Length " + str(len(dados)).encode() +
                       b" >>\nstream\n" + dados + b"\nendstream")
        ids.append(obj(f"<< /Type /Page /Parent 0 0 R /MediaBox [0 0 842 595] "
                       f"/Contents {conteudo} 0 R /Resources << /Font "
                       f"<< /F1 {fonte} 0 R /F2 {fonte_n} 0 R >> >> >>"))
    kids = " ".join(f"{i} 0 R" for i in ids)
    paginas_obj = obj(f"<< /Type /Pages /Kids [{kids}] /Count {len(ids)} >>")
    for i in ids:
        objetos[i - 1] = objetos[i - 1].replace(
            b"/Parent 0 0 R", f"/Parent {paginas_obj} 0 R".encode())
    catalogo = obj(f"<< /Type /Catalog /Pages {paginas_obj} 0 R >>")
    saida = bytearray(b"%PDF-1.4\n")
    offsets = []
    for i, conteudo in enumerate(objetos, 1):
        offsets.append(len(saida))
        saida += f"{i} 0 obj\n".encode() + conteudo + b"\nendobj\n"
    xref = len(saida)
    saida += f"xref\n0 {len(objetos) + 1}\n0000000000 65535 f \n".encode()
    for off in offsets:
        saida += f"{off:010d} 00000 n \n".encode()
    saida += (f"trailer\n<< /Size {len(objetos) + 1} /Root {catalogo} 0 R >>\n"
              f"startxref\n{xref}\n%%EOF").encode()
    with open(caminho, "wb") as f:
        f.write(saida)
    return len(paginas_cmds)


def janela(caminho_inicial=None):
    import tkinter as tk
    from tkinter import filedialog, messagebox, ttk

    # Paleta discreta do DecValidador
    FUNDO = "#e8edf3"        # cinza-azulado da janela
    CARTAO = "#ffffff"
    BORDA = "#c3cedb"
    AZUL = "#1f4e79"         # barra superior / títulos
    AZUL_CLARO = "#dce6f1"
    TEXTO = "#1c2b3a"
    ROTULO = "#5a6b7d"
    VERDE = "#1b7a2e"
    VERDE_FUNDO = "#dff2e2"
    VERMELHO = "#b00020"
    VERMELHO_FUNDO = "#fbe3e6"
    LARANJA = "#e67e00"
    AMARELO_FUNDO = "#fdf6e0"
    CINZA_FUNDO = "#e2e8f0"

    app = tk.Tk()
    app.title(f"DecValidador {VERSAO_PROGRAMA}")
    app.configure(bg=FUNDO)
    # Abre maximizada (ou do tamanho da tela) para nada ficar fora
    largura_tela = app.winfo_screenwidth()
    altura_tela = app.winfo_screenheight()
    app.geometry(f"{min(1400, largura_tela)}x{min(860, altura_tela)}+0+0")
    app.minsize(900, 560)
    try:
        app.state("zoomed")  # Windows / alguns gerenciadores Linux
    except tk.TclError:
        pass

    # Grade principal: só a área do meio (resumo + editor) cresce/encolhe;
    # barra, selo, mensagens, botões e status têm altura própria e ficam
    # sempre visíveis, mesmo em 1366x768.
    app.columnconfigure(0, weight=1)
    app.rowconfigure(3, weight=1)

    estado = {"caminho": None, "nome": "", "problemas": [], "alterado": False,
              "versao_validacao": None, "resumo": None, "dominio": None,
              "info_sequencial": None}

    estilo = ttk.Style(app)
    try:
        estilo.theme_use("clam")
    except tk.TclError:
        pass
    estilo.configure("Treeview", font=("Segoe UI", 8), rowheight=18,
                     background=CARTAO, fieldbackground=CARTAO, foreground=TEXTO)
    estilo.configure("Treeview.Heading", font=("Segoe UI", 9, "bold"),
                     background=AZUL_CLARO, foreground=AZUL)
    estilo.configure("TCombobox", font=("Segoe UI", 9))

    def cartao(pai):
        return tk.Frame(pai, bg=CARTAO, highlightbackground=BORDA,
                        highlightthickness=1, bd=0)

    def titulo_secao(pai, texto):
        return tk.Label(pai, text=texto, font=("Segoe UI", 10, "bold"),
                        fg=AZUL, bg=CARTAO, anchor="w")

    def _retangulo_arredondado(canvas, x1, y1, x2, y2, raio, **kw):
        pontos = [x1 + raio, y1, x2 - raio, y1, x2, y1, x2, y1 + raio,
                  x2, y2 - raio, x2, y2, x2 - raio, y2, x1 + raio, y2,
                  x1, y2, x1, y2 - raio, x1, y1 + raio, x1, y1]
        return canvas.create_polygon(pontos, smooth=True, **kw)

    # O canvas do tkinter não tem transparência nem gradiente: os efeitos
    # abaixo são simulados misturando cores e desenhando linha a linha.
    def _rgb(cor):
        cor = cor.lstrip("#")
        return tuple(int(cor[i:i + 2], 16) for i in (0, 2, 4))

    def _misturar(cor_a, cor_b, fracao):
        """Mistura cor_a com cor_b (fracao = quanto de cor_b, 0 a 1)."""
        a, b = _rgb(cor_a), _rgb(cor_b)
        return "#%02x%02x%02x" % tuple(
            round(a[i] + (b[i] - a[i]) * fracao) for i in range(3))

    def _clara(cor):
        r, g, b = _rgb(cor)
        return (0.299 * r + 0.587 * g + 0.114 * b) > 170

    def _cores_gradiente(cor_fundo, clarear=0.0, escurecer=0.0):
        """Topo claro e base na cor cheia (botão colorido) ou topo branco
        e base azul-acinzentada (botão claro)."""
        if _clara(cor_fundo):
            topo = cor_fundo
            base = _misturar(cor_fundo, "#9db4cc", 0.35)
        else:
            topo = _misturar(cor_fundo, "#ffffff", 0.30)
            base = _misturar(cor_fundo, "#000000", 0.12)
        if clarear:
            topo = _misturar(topo, "#ffffff", clarear)
            base = _misturar(base, "#ffffff", clarear)
        if escurecer:
            topo = _misturar(topo, "#000000", escurecer)
            base = _misturar(base, "#000000", escurecer)
        return topo, base

    def _gradiente(canvas, x1, y1, x2, y2, raio, cor_topo, cor_base):
        """Preenche o retângulo arredondado com gradiente vertical."""
        import math
        altura = max(int(y2 - y1), 1)
        for passo in range(altura + 1):
            dy = min(passo, altura - passo)
            if dy < raio:
                recuo = raio - math.sqrt(
                    max(raio * raio - (raio - dy) ** 2, 0))
            else:
                recuo = 0
            canvas.create_line(
                x1 + recuo, y1 + passo, x2 - recuo, y1 + passo,
                fill=_misturar(cor_topo, cor_base, passo / altura))

    def _sombra(canvas, x1, y1, x2, y2, raio, fundo, deslocamento, forca):
        """Sombra suave simulada: cópias arredondadas deslocadas para
        baixo/direita, mais claras quanto mais longe (translucidez
        simulada misturando a cor da sombra com o fundo)."""
        for camada in range(deslocamento, 0, -1):
            alfa = forca * (1 - (camada - 1) / (deslocamento + 1))
            cor = _misturar(fundo, "#2e4257", alfa)
            _gradiente(canvas, x1 + camada, y1 + camada,
                       x2 + camada, y2 + camada, raio, cor, cor)

    def _contorno_arredondado(canvas, x1, y1, x2, y2, raio, cor, espessura=1):
        """Contorno do retângulo arredondado com linhas e arcos de verdade
        (o polígono suavizado desvia nos cantos e não casa com o
        gradiente)."""
        canvas.create_line(x1 + raio, y1, x2 - raio, y1,
                           fill=cor, width=espessura)
        canvas.create_line(x1 + raio, y2, x2 - raio, y2,
                           fill=cor, width=espessura)
        canvas.create_line(x1, y1 + raio, x1, y2 - raio,
                           fill=cor, width=espessura)
        canvas.create_line(x2, y1 + raio, x2, y2 - raio,
                           fill=cor, width=espessura)
        for (ax1, ay1, ax2, ay2, inicio) in [
                (x1, y1, x1 + 2 * raio, y1 + 2 * raio, 90),
                (x2 - 2 * raio, y1, x2, y1 + 2 * raio, 0),
                (x2 - 2 * raio, y2 - 2 * raio, x2, y2, 270),
                (x1, y2 - 2 * raio, x1 + 2 * raio, y2, 180)]:
            canvas.create_arc(ax1, ay1, ax2, ay2, start=inicio, extent=90,
                              style="arc", outline=cor, width=espessura)

    def _texto_com_sombra(canvas, cx, cy, texto, fonte, cor_texto, cor_fundo):
        """Texto com sombra discreta deslocada 1px: escura atrás de texto
        branco, clara atrás de texto escuro (efeito relevo)."""
        sombra = (_misturar(cor_fundo, "#000000", 0.45)
                  if _clara(cor_texto) else "#d7e1ec")
        canvas.create_text(cx + 1, cy + 1, text=texto, font=fonte,
                           fill=sombra)
        canvas.create_text(cx, cy, text=texto, font=fonte, fill=cor_texto)

    def botao(pai, texto, comando, cor_fundo=CARTAO, cor_texto=AZUL, negrito=False,
              largura_max=None, largura_fixa=None, altura_fixa=None,
              fonte_tamanho=10):
        """Botão moderno desenhado em canvas (o Button do tkinter é sempre
        retangular): cantos arredondados, gradiente vertical, sombra suave
        e letras com sombreamento. Ao passar o mouse clareia e a sombra
        cresce; ao clicar, "pressiona" (desce 1px e a sombra encolhe) e o
        comando roda ao soltar o mouse dentro do botão."""
        import tkinter.font as tkfont
        fonte = tkfont.Font(family="Segoe UI", size=fonte_tamanho,
                            weight="bold" if negrito else "normal")

        def quebrar(rotulo, largura):
            if fonte.measure(rotulo) <= largura - 24:
                return [rotulo]
            linhas, atual = [], ""
            for palavra in rotulo.split():
                tentativa = (atual + " " + palavra).strip()
                if atual and fonte.measure(tentativa) > largura - 24:
                    linhas.append(atual)
                    atual = palavra
                else:
                    atual = tentativa
            if atual:
                linhas.append(atual)
            return linhas

        largura = largura_fixa or fonte.measure(texto) + 34
        if largura_max and not largura_fixa and \
                fonte.measure(texto) > largura_max - 58:
            largura = largura_max
        linhas_texto = quebrar(texto, largura)
        altura = altura_fixa or 34 + (len(linhas_texto) - 1) * 15
        fundo_pai = pai.cget("bg")
        canvas = tk.Canvas(pai, width=largura, height=altura, bg=fundo_pai,
                           highlightthickness=0, bd=0, cursor="hand2")
        visual = {"estado": "normal", "habilitado": True}

        def desenhar():
            # Moderno plano (referência 20/12): pílula sem gradiente,
            # sem sombra pesada, contorno fino; hover clareia de leve.
            canvas.delete("all")
            estado_visual = visual["estado"]
            fundo_atual = cor_fundo if visual["habilitado"] else "#cbd5e1"
            texto_atual = cor_texto if visual["habilitado"] else "#f1f5f9"
            if estado_visual == "hover" and visual["habilitado"]:
                fundo_atual = _misturar(fundo_atual, "#ffffff", 0.18) \
                    if not _clara(fundo_atual) else \
                    _misturar(fundo_atual, AZUL, 0.08)
            if estado_visual == "pressionado" and visual["habilitado"]:
                fundo_atual = _misturar(fundo_atual, "#000000", 0.08)
            x1, y1, x2, y2 = 1, 1, largura - 2, altura - 2
            raio = min(14, (y2 - y1) // 2)
            _gradiente(canvas, x1, y1, x2, y2, raio, fundo_atual, fundo_atual)
            _contorno_arredondado(
                canvas, x1, y1, x2, y2, raio,
                BORDA if _clara(fundo_atual)
                else _misturar(fundo_atual, "#000000", 0.18), 1)
            cy = (y1 + y2) / 2 - (len(linhas_texto) - 1) * 7.5
            for linha_texto in linhas_texto:
                canvas.create_text((x1 + x2) / 2, cy, text=linha_texto,
                                   font=fonte, fill=texto_atual)
                cy += 15

        def entrar(_evento):
            if visual["habilitado"] and visual["estado"] != "pressionado":
                visual["estado"] = "hover"
                desenhar()

        def sair(_evento):
            visual["estado"] = "normal"
            desenhar()

        def pressionar(_evento):
            if visual["habilitado"]:
                visual["estado"] = "pressionado"
                desenhar()

        def soltar(evento):
            dentro = 0 <= evento.x <= largura and 0 <= evento.y <= altura
            visual["estado"] = "hover" if dentro else "normal"
            desenhar()
            if dentro and visual["habilitado"]:
                comando()

        def definir_texto(novo_texto):
            nonlocal linhas_texto
            linhas_texto = quebrar(novo_texto, largura)
            desenhar()

        def definir_habilitado(habilitado):
            visual["habilitado"] = bool(habilitado)
            visual["estado"] = "normal"
            canvas.configure(cursor="hand2" if habilitado else "arrow")
            desenhar()

        canvas.definir_texto = definir_texto
        canvas.definir_habilitado = definir_habilitado
        canvas.bind("<Enter>", entrar)
        canvas.bind("<Leave>", sair)
        canvas.bind("<ButtonPress-1>", pressionar)
        canvas.bind("<ButtonRelease-1>", soltar)
        desenhar()
        return canvas

    # ---- Barra superior -------------------------------------------------
    barra = tk.Frame(app, bg=AZUL, padx=12, pady=5)
    barra.grid(row=0, column=0, sticky="ew")
    # Logo DecValidador: escudo azul com check verde (referência do
    # modelo moderno que Elvis gerou em 20/12/2026).
    logo = tk.Canvas(barra, width=34, height=34, bg=AZUL,
                     highlightthickness=0, bd=0)
    logo.pack(side="left", padx=(0, 8))
    logo.create_polygon(17, 2, 30, 6, 30, 16, 17, 32, 4, 16, 4, 6,
                        fill="#ffffff", outline="#ffffff", smooth=True)
    logo.create_polygon(17, 5, 27, 8, 27, 16, 17, 29, 7, 16, 7, 8,
                        fill=AZUL, outline=AZUL, smooth=True)
    logo.create_line(11, 17, 15, 21, 24, 11, fill="#2ecc71", width=4,
                     capstyle="round", joinstyle="round")
    tk.Label(barra, text=f"DecValidador {VERSAO_PROGRAMA}",
             font=("Segoe UI", 13, "bold italic"), fg="#ffffff",
             bg=AZUL).pack(side="left")
    tk.Label(barra, text="   Versão de destino:", font=("Segoe UI", 9),
             fg="#cfe0f1", bg=AZUL).pack(side="left")
    versao = ttk.Combobox(barra, values=VERSOES, state="readonly", width=11,
                          font=("Segoe UI", 9))
    versao.set("4.03.00")
    versao.pack(side="left", padx=(4, 14))
    botao_abrir = botao(barra, "📂 Abrir arquivo…", lambda: abrir(),
                        cor_fundo="#ffffff", cor_texto=AZUL, negrito=True)
    botao_abrir.pack(side="left")

    # Crédito + suporte no canto direito do cabeçalho (# 20/12/2026): posição fixa, fonte pequena, sem empurrar o resto.
    def abrir_suporte():
        # Tela de suporte: nome, empresa, telefone, e-mail e a dúvida;
        # Enviar manda para elvisshinzato@gmail.com pela função
        # "suporte" do Supabase (pedido de Elvis 21/12/2026).
        jan = tk.Toplevel(app)
        jan.title("Suporte DecValidador")
        jan.configure(bg=FUNDO)
        largura_tela = jan.winfo_screenwidth()
        jan.geometry(f"520x560+{max(0, largura_tela - 545)}+60")
        jan.columnconfigure(1, weight=1)
        tk.Label(jan, text="Fale com o suporte DecMed",
                 font=("Segoe UI", 13, "bold italic"), fg=AZUL,
                 bg=FUNDO).grid(row=0, column=0, columnspan=2,
                                sticky="w", padx=16, pady=(14, 2))
        tk.Label(jan, text="Preencha e clique em Enviar — a mensagem "
                           "chega direto para a DecMed.",
                 font=("Segoe UI", 9), fg=ROTULO, bg=FUNDO).grid(
                     row=1, column=0, columnspan=2, sticky="w",
                     padx=16, pady=(0, 10))
        campos_sup = [("Nome *", "nome"), ("Empresa *", "empresa"),
                      ("Telefone/WhatsApp *", "telefone"),
                      ("E-mail *", "email")]
        entradas_sup = {}
        for i, (rotulo, chave) in enumerate(campos_sup):
            tk.Label(jan, text=rotulo, font=("Segoe UI", 9, "bold"),
                     fg=ROTULO, bg=FUNDO, anchor="w").grid(
                         row=i + 2, column=0, sticky="w", padx=(16, 8),
                         pady=4)
            entrada = tk.Entry(jan, font=("Segoe UI", 10), relief="solid",
                               bd=1)
            entrada.grid(row=i + 2, column=1, sticky="ew",
                         padx=(0, 16), pady=4, ipady=3)
            entradas_sup[chave] = entrada
        tk.Label(jan, text="Sua dúvida/mensagem *",
                 font=("Segoe UI", 9, "bold"), fg=ROTULO, bg=FUNDO,
                 anchor="w").grid(row=6, column=0, columnspan=2,
                                  sticky="w", padx=16, pady=(10, 4))
        texto_sup = tk.Text(jan, font=("Segoe UI", 10), height=8,
                            relief="solid", bd=1, wrap="word")
        texto_sup.grid(row=7, column=0, columnspan=2, sticky="nsew",
                       padx=16)
        jan.rowconfigure(7, weight=1)
        rotulo_sup = tk.Label(jan, text="", font=("Segoe UI", 9),
                              fg=ROTULO, bg=FUNDO, wraplength=480,
                              justify="left")
        rotulo_sup.grid(row=8, column=0, columnspan=2, sticky="w",
                        padx=16, pady=(8, 0))
        def enviar_suporte():
            dados = {k: e.get().strip() for k, e in entradas_sup.items()}
            dados["mensagem"] = texto_sup.get("1.0", "end-1c").strip()
            dados["versao"] = VERSAO_PROGRAMA
            if not all(dados[k] for k in
                       ("nome", "empresa", "telefone", "email",
                        "mensagem")):
                rotulo_sup.configure(
                    text="Preencha todos os campos: nome, empresa, "
                         "telefone, e-mail e a mensagem.",
                    fg=VERMELHO)
                return
            rotulo_sup.configure(text="Enviando…", fg=ROTULO)
            jan.update_idletasks()
            try:
                _supabase_json("POST", "/functions/v1/suporte", dados)
            except ErroConta as e:
                rotulo_sup.configure(
                    text=f"Não consegui enviar agora ({e}). Tente de "
                         "novo ou escreva para "
                         "elvisshinzato@gmail.com.", fg=VERMELHO)
                return
            rotulo_sup.configure(
                text="Mensagem enviada! A DecMed responde no e-mail "
                     "informado.", fg=VERDE)
            status.configure(text="Mensagem de suporte enviada.")
            jan.after(1800, jan.destroy)
        quadro_sup = tk.Frame(jan, bg=FUNDO)
        quadro_sup.grid(row=9, column=0, columnspan=2, sticky="w",
                        padx=16, pady=14)
        botao(quadro_sup, "✉ Enviar", enviar_suporte, VERDE, "#ffffff",
              True, largura_fixa=150, altura_fixa=36).pack(side="left")
        botao(quadro_sup, "Cancelar", jan.destroy, CARTAO, AZUL, False,
              largura_fixa=130, altura_fixa=36).pack(side="left",
                                                     padx=(8, 0))

    def verificar_atualizacoes(automatico=False):
        status.configure(text="Verificando atualizações no GitHub…")

        def consultar():
            try:
                resultado = verificar_atualizacao_release()
                erro = None
            except Exception as e:  # sem internet, repo sem release etc.
                resultado, erro = None, e
            app.after(0, lambda: mostrar(resultado, erro))

        def mostrar(resultado, erro):
            if erro is not None:
                if automatico:
                    return
                status.configure(
                    text="Não consegui verificar atualizações (sem "
                         "internet ou GitHub fora do ar). Tente de novo "
                         "mais tarde.")
                messagebox.showwarning(
                    "DecValidador",
                    "Não consegui verificar se há versão nova.\n\n"
                    "Confira a internet e tente de novo. Você também "
                    f"pode baixar direto em:\n{URL_REPO_GITHUB}/releases")
                return
            if resultado["estado"] == "atualizada":
                if automatico:
                    return
                status.configure(
                    text=f"Você já está na versão mais nova "
                         f"({resultado['versao_atual']}).")
                messagebox.showinfo(
                    "DecValidador",
                    f"Você já está na versão mais nova "
                    f"({resultado['versao_atual']}).")
                return
            texto = (f"Há uma versão nova: {resultado['versao_nova']} "
                     f"(a sua é {resultado['versao_atual']}).")
            if resultado["resumo"]:
                texto += f"\n\nNovidades:\n{resultado['resumo']}"
            texto += "\n\nQuer baixar agora?"
            status.configure(
                text=f"Versão nova disponível: "
                     f"{resultado['versao_nova']} (a sua é "
                     f"{resultado['versao_atual']}).")
            if messagebox.askyesno("DecValidador — atualização", texto):
                import webbrowser
                webbrowser.open(resultado["url_download"]
                                or resultado["url_release"])

        import threading
        threading.Thread(target=consultar, daemon=True).start()

    botao(barra, "✉ Suporte", abrir_suporte, cor_fundo="#ffffff",
          cor_texto=AZUL, largura_fixa=96, altura_fixa=28).pack(
              side="right")
    botao(barra, "⬇ Verificar atualizações", verificar_atualizacoes,
          cor_fundo="#ffffff", cor_texto=AZUL, largura_fixa=190,
          altura_fixa=28).pack(side="right", padx=(0, 6))
    # Ao abrir, avisa sozinho se houver versão nova.
    app.after(2500, lambda: verificar_atualizacoes(automatico=True))
    tk.Label(barra, text="Desenvolvido por DecMed   ",
             font=("Segoe UI", 8), fg="#cfe0f1", bg=AZUL).pack(side="right")
    # Conta/inscrição no cabeçalho, posição fixa à esquerda do crédito.
    conta = {"sessao": None, "acesso": None, "liberado": False,
             "arquivo_pendente": caminho_inicial}
    botao_sair = botao(barra, "Sair", lambda: sair_conta(),
                       cor_fundo="#ffffff", cor_texto=AZUL,
                       largura_fixa=64, altura_fixa=28)
    botao_sair.pack(side="right", padx=(0, 6))
    botao_inscricoes = botao(barra, "Inscrições",
                             lambda: abrir_painel_inscricoes(),
                             cor_fundo="#ffffff", cor_texto=AZUL,
                             largura_fixa=104, altura_fixa=28)
    botao_inscricoes.pack(side="right", padx=(0, 6))
    rotulo_validade = tk.Label(barra, text="", font=("Segoe UI", 9, "bold"),
                               fg="#ffffff", bg=AZUL)
    rotulo_validade.pack(side="right", padx=(0, 10))
    botao_sair.pack_forget()
    botao_inscricoes.pack_forget()
    botao_abrir.pack_forget()  # só aparece com inscrição válida

    # ---- Selo de validade (faixa arredondada) ----------------------------
    selo = tk.Canvas(app, height=36, bg=FUNDO, highlightthickness=0, bd=0)
    selo.grid(row=1, column=0, sticky="ew", padx=10, pady=(7, 0))
    # Abas de arquivos abertos (vários lotes ao mesmo tempo, como no
    # concorrente): cada aba guarda texto e estado do seu arquivo.
    quadro_abas = tk.Frame(app, bg=FUNDO)
    quadro_abas.grid(row=2, column=0, sticky="ew", padx=10, pady=(4, 0))
    abas_abertas = []  # [{caminho, nome, texto, alterado, versao_validacao}]
    aba_atual = [None]
    def redesenhar_abas():
        for filho in quadro_abas.winfo_children():
            filho.destroy()
        for i, aba in enumerate(abas_abertas):
            ativa = i == aba_atual[0]
            nome_curto = aba["nome"]
            if len(nome_curto) > 26:
                nome_curto = nome_curto[:12] + "…" + nome_curto[-13:]
            rotulo = ("● " if aba["alterado"] else "") + nome_curto
            largura = min(260, 56 + len(rotulo) * 7)
            canvas = tk.Canvas(quadro_abas, width=largura, height=30,
                               bg=FUNDO, highlightthickness=0, bd=0,
                               cursor="hand2")
            canvas.pack(side="left", padx=(0, 3))
            fundo = AZUL if ativa else "#dbe5f0"
            # Aba de verdade: topo arredondado, base reta encostando
            # no conteúdo, como aba de navegador.
            # Pílula arredondada comum (pedido de Elvis 20/12)
            _gradiente(canvas, 1, 1, largura - 2, 29, 14, fundo, fundo)
            _contorno_arredondado(canvas, 1, 1, largura - 2, 29, 14,
                                  BORDA, 1)
            canvas.create_text(
                (largura - 18) / 2, 16, text=rotulo,
                font=("Segoe UI", 8, "bold" if ativa else "normal"),
                fill="#ffffff" if ativa else AZUL)
            canvas.create_text(
                largura - 12, 15, text="✕", font=("Segoe UI", 9, "bold"),
                fill="#ffffff" if ativa else VERMELHO)
            def clicar(evento, i=i, largura=largura):
                if evento.x > largura - 22:
                    fechar_aba(i)
                else:
                    trocar_aba(i)
            canvas.bind("<Button-1>", clicar)
    def guardar_aba_atual():
        if aba_atual[0] is not None and abas_abertas:
            aba = abas_abertas[aba_atual[0]]
            aba["texto"] = texto_editor()
            aba["alterado"] = estado["alterado"]
            aba["versao_validacao"] = estado.get("versao_validacao")
    def trocar_aba(i):
        if i == aba_atual[0]:
            return
        guardar_aba_atual()
        aba_atual[0] = i
        aba = abas_abertas[i]
        estado["caminho"] = aba["caminho"]
        estado["nome"] = aba["nome"]
        estado["versao_validacao"] = aba.get("versao_validacao")
        estado["info_sequencial"] = None
        app.title(f"DecValidador {VERSAO_PROGRAMA} - [{aba['nome']}]")
        definir_texto(aba["texto"])
        estado["alterado"] = aba["alterado"]
        redesenhar_abas()
        analisar_e_mostrar(f"Arquivo {aba['nome']} (aba {i + 1} de "
                           f"{len(abas_abertas)}).")
    def fechar_aba(i):
        guardar_aba_atual()
        aba = abas_abertas[i]
        if aba["alterado"] and not messagebox.askyesno(
                "DecValidador",
                f"{aba['nome']} tem alterações não salvas. Fechar mesmo assim?"):
            return
        del abas_abertas[i]
        if not abas_abertas:
            aba_atual[0] = None
            estado["caminho"] = None
            estado["nome"] = ""
            definir_texto("")
            redesenhar_abas()
            analisar_e_mostrar("Nenhum arquivo aberto.")
            return
        aba_atual[0] = min(i, len(abas_abertas) - 1)
        aba = abas_abertas[aba_atual[0]]
        estado["caminho"] = aba["caminho"]
        estado["nome"] = aba["nome"]
        estado["versao_validacao"] = aba.get("versao_validacao")
        estado["info_sequencial"] = None
        app.title(f"DecValidador {VERSAO_PROGRAMA} - [{aba['nome']}]")
        definir_texto(aba["texto"])
        estado["alterado"] = aba["alterado"]
        redesenhar_abas()
        analisar_e_mostrar(f"Arquivo {aba['nome']}.")
    estado["selo"] = ("Abra um arquivo XML para começar.", ROTULO, CINZA_FUNDO)

    def desenhar_selo(_evento=None):
        # Mesmo estilo dos botões: gradiente, sombra suave e letras com
        # sombreamento.
        texto, cor_texto, cor_fundo = estado["selo"]
        largura = max(selo.winfo_width(), 200)
        selo.delete("all")
        x1, y1, x2, y2 = 2, 2, largura - 6, 31
        _sombra(selo, x1, y1, x2, y2, 14, FUNDO, 3, 0.25)
        topo, base = _cores_gradiente(cor_fundo)
        _gradiente(selo, x1, y1, x2, y2, 14, topo, base)
        _contorno_arredondado(selo, x1, y1, x2, y2, 14,
                              _misturar(cor_fundo, "#000000", 0.18), 1)
        _texto_com_sombra(selo, (x1 + x2) / 2, (y1 + y2) / 2, texto,
                          ("Segoe UI", 12, "bold"), cor_texto, cor_fundo)
    selo.bind("<Configure>", desenhar_selo)

    def atualizar_selo():
        if not estado["nome"] and not texto_editor().strip():
            estado["selo"] = ("Abra um arquivo XML para começar.", ROTULO, CINZA_FUNDO)
        else:
            erros = sum(1 for pr in estado["problemas"] if pr["nivel"] == "erro")
            avisos = sum(1 for pr in estado["problemas"] if pr["nivel"] == "aviso")
            extra = f"  ·  {avisos} aviso(s)" if avisos else ""
            resumo = estado.get("resumo") or {}
            na_versao = (f" na versão {resumo['versao_validacao']}"
                         if resumo.get("versao_validacao") else "")
            if erros:
                estado["selo"] = (f"✗ {erros} erro(s){na_versao}{extra}",
                                  "#ffffff", VERMELHO)
            else:
                estado["selo"] = (f"✓ Válido{na_versao} — sem erros{extra}",
                                  "#ffffff", VERDE)
        desenhar_selo()

    # ---- Área principal: resumo | editor --------------------------------
    principal = tk.Frame(app, bg=FUNDO)
    principal.grid(row=3, column=0, sticky="nsew", padx=10, pady=7)
    principal.columnconfigure(0, weight=0, minsize=430)
    principal.columnconfigure(1, weight=1)
    principal.rowconfigure(0, weight=1)

    esquerda = cartao(principal)
    esquerda.grid(row=0, column=0, sticky="nsew", padx=(0, 10))
    esquerda.columnconfigure(0, weight=1)
    esquerda.rowconfigure(0, weight=1)
    # Resumo com rolagem vertical: mesmo com hash em 2 linhas e as linhas
    # de valor informado/diferença, tudo fica alcançável em telas baixas.
    tela_resumo = tk.Canvas(esquerda, bg=CARTAO, highlightthickness=0, bd=0)
    tela_resumo.grid(row=0, column=0, sticky="nsew")
    rolagem_resumo = tk.Scrollbar(esquerda, orient="vertical",
                                  command=tela_resumo.yview)
    rolagem_resumo.grid(row=0, column=1, sticky="ns")
    tela_resumo.configure(yscrollcommand=rolagem_resumo.set)
    conteudo_resumo = tk.Frame(tela_resumo, bg=CARTAO)
    janela_resumo = tela_resumo.create_window((0, 0), window=conteudo_resumo,
                                              anchor="nw")
    conteudo_resumo.columnconfigure(1, weight=1)
    conteudo_resumo.bind(
        "<Configure>",
        lambda _e: tela_resumo.configure(scrollregion=tela_resumo.bbox("all")))
    tela_resumo.bind(
        "<Configure>",
        lambda e: tela_resumo.itemconfigure(janela_resumo, width=e.width))
    def _rolar_resumo(evento):
        tela_resumo.yview_scroll(int(-evento.delta / 120) or
                                 (-1 if evento.delta > 0 else 1), "units")
    tela_resumo.bind("<MouseWheel>", _rolar_resumo)
    conteudo_resumo.bind("<MouseWheel>", _rolar_resumo)
    esquerda = conteudo_resumo
    tk.Label(esquerda, text="Arquivo TISS", font=("Segoe UI", 10, "bold"),
             fg=AZUL, bg=CARTAO, anchor="w").grid(
        row=0, column=0, columnspan=2, sticky="w", padx=10, pady=(4, 0))
    campos_resumo = [
        ("nome", "Nome"), ("tamanho", "Tamanho"), ("versao", "Versão do arquivo"),
        ("versao_validacao", "Validando na versão"),
        ("tipo_transacao", "Transação"), ("hash", "Hash atual"),
        ("hash_status", ""),
        ("prestador", "Prestador"), ("operadora", "Operadora (ANS)"),
        ("numero_lote", "Nº do Lote"), ("tipo_guia", "Tipo de Guia"),
        ("qtd_guias", "Qtd Guias"), ("valor_somado", "Valor total somado"),
        ("valor_informado", "Valor informado"), ("valor_diferenca", "Diferença"),
    ]
    rotulos = {}
    rotulos_campo = {}
    linhas_resumo = {}
    for i, (chave, rotulo) in enumerate(campos_resumo, start=1):
        rotulo_widget = tk.Label(esquerda, text=rotulo, font=("Segoe UI", 8, "bold"),
                                 fg=ROTULO, bg=CARTAO, anchor="nw")
        rotulo_widget.grid(row=i, column=0, sticky="nw", padx=(10, 6), pady=0)
        # Fonte menor para o resumo inteiro caber sem corte; hash em itálico
        if chave == "hash":
            fonte = ("Segoe UI", 7, "italic")
        elif chave == "hash_status":
            fonte = ("Segoe UI", 9, "bold italic")
        else:
            fonte = ("Segoe UI", 8)
        valor = tk.Label(esquerda, text="—", font=fonte, fg=TEXTO, bg=CARTAO,
                         anchor="nw",
                         wraplength=260 if chave == "hash" else 175,
                         justify="left")
        valor.grid(row=i, column=1, sticky="nw", padx=(0, 8), pady=0)
        rotulos[chave] = valor
        rotulos_campo[chave] = rotulo_widget
        linhas_resumo[chave] = i
        rotulo_widget.bind("<MouseWheel>", _rolar_resumo)
        valor.bind("<MouseWheel>", _rolar_resumo)

    direita = cartao(principal)
    direita.grid(row=0, column=1, sticky="nsew")
    direita.columnconfigure(0, weight=1)
    direita.rowconfigure(1, weight=1)
    titulo_secao(direita, "Editor XML (editável)").grid(
        row=0, column=0, sticky="w", padx=12, pady=(10, 6))
    quadro_editor = tk.Frame(direita, bg=CARTAO)
    quadro_editor.grid(row=1, column=0, sticky="nsew", padx=10)
    quadro_editor.columnconfigure(1, weight=1)
    quadro_editor.rowconfigure(0, weight=1)
    numeros = tk.Text(quadro_editor, width=5, font=("Consolas", 9), bg="#f0f4f8",
                      fg="#8a99a8", state="disabled", wrap="none", takefocus=0,
                      relief="flat", bd=0)
    numeros.grid(row=0, column=0, sticky="ns")
    editor = tk.Text(quadro_editor, font=("Consolas", 9), wrap="none", undo=True,
                     bg=CARTAO, fg=TEXTO, relief="flat", bd=0,
                     insertbackground=AZUL)
    editor.grid(row=0, column=1, sticky="nsew")
    rolagem_y = tk.Scrollbar(quadro_editor, orient="vertical")
    rolagem_y.grid(row=0, column=2, sticky="ns")
    rolagem_x = tk.Scrollbar(direita, orient="horizontal", command=editor.xview)
    rolagem_x.grid(row=2, column=0, sticky="ew", padx=10, pady=(0, 8))
    editor.configure(xscrollcommand=rolagem_x.set)
    editor.tag_configure("destaque", background="#fff3a6")

    def sincronizar_numeros(*_):
        total = int(editor.index("end-1c").split(".")[0])
        numeros.configure(state="normal")
        numeros.delete("1.0", "end")
        numeros.insert("1.0", "\n".join(str(i) for i in range(1, total + 1)))
        numeros.configure(state="disabled")
        numeros.yview_moveto(editor.yview()[0])

    def ao_rolar(*args):
        editor.yview(*args)
        numeros.yview(*args)
    rolagem_y.configure(command=ao_rolar)
    editor.configure(yscrollcommand=lambda a, b: (rolagem_y.set(a, b),
                                                  numeros.yview_moveto(float(a))))

    # ---- Painel inferior: mensagens | tabela de domínio -----------------
    inferior = tk.Frame(app, bg=FUNDO, height=364)
    inferior.grid(row=4, column=0, sticky="ew", padx=10)
    inferior.grid_propagate(False)  # altura fixa: clicar num erro nao empurra a tela
    inferior.columnconfigure(0, weight=0, minsize=430)
    inferior.columnconfigure(1, weight=1)
    inferior.rowconfigure(0, weight=1)

    def _ajustar_altura_inferior(evento):
        # So o redimensionar da janela muda a altura da faixa inferior;
        # selecionar erro/opcoes de conserto nunca muda a geometria.
        if evento.widget is not app:
            return
        alvo = max(300, min(395, int(evento.height * 0.475)))
        if abs(inferior.winfo_height() - alvo) > 2:
            inferior.configure(height=alvo)
    app.bind("<Configure>", _ajustar_altura_inferior, add="+")
    painel_msg = cartao(inferior)
    painel_msg.grid(row=0, column=1, sticky="nsew")
    painel_msg.columnconfigure(0, weight=1)
    painel_msg.rowconfigure(1, weight=1)
    titulo_secao(painel_msg, "Mensagens — clique duas vezes num erro para ir à linha dele; "
                             "corrija só se concordar").grid(
        row=0, column=0, sticky="w", padx=12, pady=(8, 4))
    quadro_msg = tk.Frame(painel_msg, bg=CARTAO)
    quadro_msg.grid(row=1, column=0, sticky="nsew", padx=10, pady=(0, 10))
    quadro_msg.columnconfigure(0, weight=1)
    quadro_msg.rowconfigure(0, weight=1)
    mensagens = ttk.Treeview(quadro_msg, columns=("nivel", "linha", "mensagem", "correcao"),
                             show="headings", height=6)
    mensagens.heading("nivel", text="Tipo")
    mensagens.heading("linha", text="Linha")
    mensagens.heading("mensagem", text="Mensagem")
    mensagens.heading("correcao", text="Corrigir ▸ clique aqui")
    mensagens.column("nivel", width=58, stretch=False)
    mensagens.column("linha", width=44, stretch=False, anchor="center")
    mensagens.column("mensagem", width=548, stretch=True)
    mensagens.column("correcao", width=196, stretch=False)
    mensagens.grid(row=0, column=0, sticky="nsew")
    rolagem_msg = tk.Scrollbar(quadro_msg, orient="vertical", command=mensagens.yview)
    rolagem_msg.grid(row=0, column=1, sticky="ns")
    mensagens.configure(yscrollcommand=rolagem_msg.set)
    mensagens.tag_configure("erro", foreground=VERMELHO, background=VERMELHO_FUNDO)
    mensagens.tag_configure("aviso", foreground="#8a6100", background=AMARELO_FUNDO)
    mensagens.tag_configure("info", foreground=AZUL, background=AZUL_CLARO)
    mensagens.tag_configure("ok", foreground=VERDE, background=VERDE_FUNDO)
    # Detalhe da mensagem selecionada, com quebra de linha: a tabela pode
    # cortar o texto à direita, aqui ele aparece inteiro.
    quadro_detalhe = tk.Frame(painel_msg, bg=CARTAO, height=100)
    quadro_detalhe.grid(row=2, column=0, sticky="ew", padx=10, pady=(0, 10))
    quadro_detalhe.grid_propagate(False)  # altura fixa, rola por dentro
    quadro_detalhe.columnconfigure(0, weight=1)
    quadro_detalhe.rowconfigure(0, weight=1)
    detalhe_msg = tk.Text(quadro_detalhe, height=4, font=("Segoe UI", 9),
                          fg=TEXTO, bg=AZUL_CLARO, wrap="word",
                          relief="flat", bd=0, padx=10, pady=6,
                          state="disabled", takefocus=0)
    detalhe_msg.grid(row=0, column=0, sticky="nsew")
    rolagem_detalhe = tk.Scrollbar(quadro_detalhe, orient="vertical",
                                   command=detalhe_msg.yview)
    rolagem_detalhe.grid(row=0, column=1, sticky="ns")
    detalhe_msg.configure(yscrollcommand=rolagem_detalhe.set)

    def definir_detalhe(texto, fundo=AZUL_CLARO):
        detalhe_msg.configure(state="normal", bg=fundo)
        detalhe_msg.delete("1.0", "end")
        detalhe_msg.insert("1.0", texto)
        detalhe_msg.configure(state="disabled")
        detalhe_msg.yview_moveto(0)
    definir_detalhe("Selecione uma mensagem para ler o texto completo aqui.")

    # Tabela de domínio do campo defeituoso (20/12/2026): ao
    # selecionar um erro de campo com domínio, a lista de valores aparece
    # aqui com pesquisa; clicar num valor preenche o campo na linha certa.
    painel_dom = cartao(inferior)
    painel_dom.grid(row=0, column=0, sticky="nsew", padx=(0, 10))
    painel_dom.columnconfigure(0, weight=1)
    painel_dom.rowconfigure(0, weight=1)
    # Conteudo do painel rola por dentro (canvas + barrinha): selecionar
    # erro com muitas opcoes nunca empurra resumo/editor/mensagens.
    tela_dom = tk.Canvas(painel_dom, bg=CARTAO, highlightthickness=0, bd=0)
    tela_dom.grid(row=0, column=0, sticky="nsew")
    rolagem_painel_dom = tk.Scrollbar(painel_dom, orient="vertical",
                                      command=tela_dom.yview)
    rolagem_painel_dom.grid(row=0, column=1, sticky="ns")
    tela_dom.configure(yscrollcommand=rolagem_painel_dom.set)
    conteudo_dom = tk.Frame(tela_dom, bg=CARTAO)
    janela_dom = tela_dom.create_window((0, 0), window=conteudo_dom,
                                        anchor="nw")
    conteudo_dom.columnconfigure(0, weight=1)
    conteudo_dom.bind(
        "<Configure>",
        lambda _e: tela_dom.configure(scrollregion=tela_dom.bbox("all")))
    tela_dom.bind(
        "<Configure>",
        lambda e: tela_dom.itemconfigure(janela_dom, width=e.width))

    def _rolar_painel_dom(evento):
        tela_dom.yview_scroll(int(-evento.delta / 120) or
                              (-1 if evento.delta > 0 else 1), "units")
    tela_dom.bind("<MouseWheel>", _rolar_painel_dom)
    conteudo_dom.bind("<MouseWheel>", _rolar_painel_dom)
    painel_dom = conteudo_dom
    titulo_dom = titulo_secao(painel_dom, "Tabela de domínio")
    titulo_dom.grid(row=0, column=0, sticky="w", padx=12, pady=(8, 2))
    orientacao_dom = tk.Label(
        painel_dom, text="Selecione um erro de campo com tabela de domínio "
        "(CBOS, tipoAtendimento...) que os valores aparecem aqui.",
        font=("Segoe UI", 8), fg=ROTULO, bg=CARTAO, anchor="nw",
        justify="left", wraplength=370, padx=12)
    orientacao_dom.grid(row=1, column=0, sticky="ew", pady=(0, 4))
    busca_dom = tk.Entry(painel_dom, font=("Segoe UI", 9), relief="solid",
                         bd=1, state="disabled")
    busca_dom.grid(row=2, column=0, sticky="ew", padx=12, pady=(0, 4))
    quadro_dom = tk.Frame(painel_dom, bg=CARTAO)
    quadro_dom.grid(row=3, column=0, sticky="nsew", padx=(12, 0), pady=(0, 4))
    quadro_dom.columnconfigure(0, weight=1)
    quadro_dom.rowconfigure(0, weight=1)
    lista_dom = tk.Listbox(quadro_dom, font=("Segoe UI", 9), height=5,
                           activestyle="none", relief="solid", bd=1,
                           selectbackground=AZUL_CLARO, selectforeground=TEXTO,
                           exportselection=False)
    lista_dom.grid(row=0, column=0, sticky="nsew")
    rolagem_dom = tk.Scrollbar(quadro_dom, orient="vertical",
                               command=lista_dom.yview)
    rolagem_dom.grid(row=0, column=1, sticky="ns", padx=(0, 12))
    lista_dom.configure(yscrollcommand=rolagem_dom.set)
    for _w in (titulo_dom, orientacao_dom, busca_dom):
        _w.bind("<MouseWheel>", _rolar_painel_dom)
    # Dois botões lado a lado, mesmo tamanho, sempre no mesmo lugar
    # (20/12/2026): preencher só esta ocorrência ou preencher
    # para todos com o mesmo problema, com a contagem no botão.
    quadro_botoes_dom = tk.Frame(painel_dom, bg=CARTAO, height=44)
    quadro_botoes_dom.grid(row=4, column=0, sticky="ew", padx=12,
                           pady=(0, 6))
    quadro_botoes_dom.grid_propagate(False)
    quadro_botoes_dom.columnconfigure(0, weight=1)
    quadro_botoes_dom.columnconfigure(1, weight=1)
    botao_dom = botao(quadro_botoes_dom,
                      "✔ Preencher com o valor escolhido",
                      lambda: aplicar_valor_dominio(), LARANJA, "#ffffff",
                      True, largura_fixa=150, altura_fixa=32, fonte_tamanho=7)
    botao_dom.grid(row=0, column=0, padx=(0, 4))
    botao_dom_todos = botao(quadro_botoes_dom,
                            "✔ Preencher para todos (0)",
                            lambda: aplicar_valor_dominio(todos=True),
                            LARANJA, "#ffffff", True,
                            largura_fixa=150, altura_fixa=32, fonte_tamanho=7)
    botao_dom_todos.grid(row=0, column=1, padx=(4, 0))
    for _b in (botao_dom, botao_dom_todos):
        _b.bind("<MouseWheel>", _rolar_painel_dom)
        _b.definir_habilitado(False)
    # Consertos do erro estrutural selecionado (remover / substituir /
    # inserir / mover), um botão por opção — nada sem o clique dele.
    quadro_valor_livre = tk.Frame(painel_dom, bg=CARTAO)
    quadro_valor_livre.grid(row=5, column=0, sticky="ew", padx=12,
                            pady=(0, 6))
    tk.Label(quadro_valor_livre,
             text="Ou escreva o valor do campo selecionado:",
             font=("Segoe UI", 8, "bold"), fg=ROTULO, bg=CARTAO,
             anchor="w").pack(anchor="w")
    valor_livre = tk.Entry(quadro_valor_livre, font=("Segoe UI", 10),
                           relief="solid", bd=1)
    valor_livre.pack(fill="x", pady=(2, 4), ipady=3)
    botao_valor_livre = botao(
        quadro_valor_livre, "✔ Aplicar valor escrito",
        lambda: aplicar_valor_livre(), VERDE, "#ffffff", True,
        largura_fixa=150, altura_fixa=28, fonte_tamanho=7)
    botao_valor_livre.pack(side="left")
    botao_valor_todos = botao(
        quadro_valor_livre, "✔ Aplicar para todos iguais",
        lambda: aplicar_valor_livre(todos=True), LARANJA, "#ffffff", True,
        largura_fixa=150, altura_fixa=28, fonte_tamanho=7)
    botao_valor_todos.pack(side="left", padx=(6, 0))
    quadro_consertos = tk.Frame(painel_dom, bg=CARTAO)
    quadro_consertos.grid(row=6, column=0, sticky="ew", padx=12, pady=(0, 10))

    # ---- Botões e status (sempre visíveis) -------------------------------
    botoes = tk.Frame(app, bg=FUNDO, padx=10, pady=6)
    botoes.grid(row=5, column=0, sticky="ew")
    status = tk.Label(app, text="Abra um arquivo XML para começar.",
                      font=("Segoe UI", 9), fg=ROTULO, bg=FUNDO,
                      anchor="w", padx=12, justify="left", wraplength=1330)
    status.grid(row=6, column=0, sticky="ew", pady=(0, 5))

    def texto_editor():
        return editor.get("1.0", "end-1c")

    def definir_texto(texto):
        editor.delete("1.0", "end")
        editor.insert("1.0", texto)
        editor.edit_modified(False)
        estado["alterado"] = False
        sincronizar_numeros()

    def analisar_e_mostrar(mensagem_status=None):
        texto = texto_editor()
        if not texto.strip():
            atualizar_selo()
            return
        # versaoPadrao/Padrao é renomeado automaticamente aqui (abrir,
        # recalcular erros e trocar a versão de destino passam por esta
        # função). A alteração fica só no editor até salvar.
        texto, resumo, problemas = analisar_com_normalizacao(
            texto, versao.get(), estado["nome"],
            versao_validacao=estado["versao_validacao"])
        # Informação do sequencialItem fica na lista uma única vez:
        # corrigido ao abrir, ela não some nem duplica ao recalcular
        # ou converter de novo. Se a correção veio da conversão (o
        # texto já chega corrigido), recupera a informação da
        # descrição da ação para também entrar na lista embaixo.
        info_seq = next((pr for pr in problemas
                         if pr["nivel"] == "info"
                         and pr.get("campo") == "sequencialItem"), None)
        if info_seq is None and mensagem_status \
                and "Informação:" in mensagem_status \
                and "sequencialItem" in mensagem_status:
            m = re.search(
                r"(Informação:.*?sequencialItem.*?)"
                r"(?=(?:; Zero à esquerda)|(?:\. Hash recalculado)"
                r"|(?: \(ainda não salvo\))|$)",
                mensagem_status, flags=re.DOTALL)
            if m:
                info_seq = problema(
                    "info", m.group(1).strip(), None, "",
                    "sequencialItem",
                    linha=linha_campo(texto, "sequencialItem"),
                    campo="sequencialItem")
        if info_seq is not None:
            estado["info_sequencial"] = info_seq
        if estado["info_sequencial"] is not None and not any(
                pr["nivel"] == "info"
                and pr.get("campo") == "sequencialItem"
                for pr in problemas):
            problemas = ordenar_problemas(
                problemas + [estado["info_sequencial"]])
        if texto != texto_editor():
            definir_texto(texto)
            estado["alterado"] = True
        tamanho = len(texto.encode("iso-8859-1", "replace"))
        if resumo:
            resumo["tamanho"] = tamanho
        estado["problemas"] = problemas
        estado["resumo"] = resumo
        if resumo:
            # Consulta não tem valor total informado: ocultar as linhas
            # "Valor informado"/"Diferença" para o resumo ficar limpo,
            # mostrando só a somatória.
            tem_informado = resumo["valor_informado"] is not None
            for chave in ("valor_informado", "valor_diferenca"):
                if tem_informado:
                    rotulos_campo[chave].grid(row=linhas_resumo[chave], column=0,
                                              sticky="nw", padx=(10, 6), pady=0)
                    rotulos[chave].grid(row=linhas_resumo[chave], column=1,
                                        sticky="nw", padx=(0, 8), pady=0)
                else:
                    rotulos_campo[chave].grid_remove()
                    rotulos[chave].grid_remove()
            for chave, _ in campos_resumo:
                valor = resumo[chave]
                if chave == "tamanho":
                    valor = f"{valor / 1024:.2f} KB ({valor} bytes)".replace(".", ",")
                elif chave == "hash_status":
                    rotulos[chave].configure(
                        fg=VERDE if resumo["hash_confere"] else VERMELHO)
                elif chave == "hash":
                    rotulos[chave].configure(
                        fg=VERDE if resumo["hash_confere"] else VERMELHO)
                elif chave in ("valor_somado", "valor_informado", "valor_diferenca"):
                    valor = fmt_brl(valor)
                    cor = TEXTO
                    if chave == "valor_diferenca" and resumo["valor_diferenca"] is not None:
                        cor = VERMELHO if abs(resumo["valor_diferenca"]) > 0.01 else VERDE
                    rotulos[chave].configure(fg=cor)
                rotulos[chave].configure(text=str(valor))
        else:
            # XML inválido: hash não pôde ser verificado
            rotulos["hash_status"].configure(text="✗ não verificado (XML inválido)",
                                             fg=VERMELHO)
        mensagens.delete(*mensagens.get_children())
        definir_detalhe("Selecione uma mensagem para ler o texto "
                        "completo aqui.")
        rotulos_nivel = {"erro": "ERRO", "aviso": "Aviso", "info": "Info"}
        # Quebra de linha dentro da célula (20/12/2026): a
        # mensagem longa não pode ficar cortada na horizontal sem
        # jeito de ler. A altura da linha acompanha a mensagem mais
        # longa da lista; a rolagem é só vertical, dentro do painel.
        import textwrap
        maior = 1
        linhas_prontas = []
        for pr in problemas:
            msg_quebrada = "\n".join(
                textwrap.wrap(pr["mensagem"], width=84)) or pr["mensagem"]
            cor_quebrada = "\n".join(
                textwrap.wrap(pr["rotulo_acao"] or "—", width=30))
            maior = max(maior, msg_quebrada.count("\n") + 1,
                        cor_quebrada.count("\n") + 1)
            linhas_prontas.append((msg_quebrada, cor_quebrada))
        estilo.configure("Treeview",
                         rowheight=max(18, min(68, maior * 13 + 5)))
        for i, pr in enumerate(problemas):
            mensagens.insert("", "end", iid=str(i),
                             values=(rotulos_nivel.get(pr["nivel"], pr["nivel"]),
                                     pr.get("linha") or "—",
                                     linhas_prontas[i][0],
                                     linhas_prontas[i][1]),
                             tags=(pr["nivel"],))
        erros = sum(1 for pr in problemas if pr["nivel"] == "erro")
        avisos = sum(1 for pr in problemas if pr["nivel"] == "aviso")
        if not erros and not avisos:
            validando = (resumo or {}).get("versao_validacao", versao.get())
            mensagens.insert("", "end", values=("OK", "—", "Nenhum erro ou aviso encontrado "
                             f"na versão {validando}.", ""), tags=("ok",))
        infos = [pr["mensagem"] for pr in problemas if pr["nivel"] == "info"]
        # Zero automático aparece primeiro no status (quantos acertados)
        infos.sort(key=lambda m: 0 if m.startswith("Zero à esquerda") else 1)
        texto_status = mensagem_status or (
            f"Análise concluída: {erros} erro(s), {avisos} aviso(s). "
            "Você decide o que corrigir.")
        infos = [i for i in infos if i not in texto_status]
        if infos:
            texto_status += " " + " ".join(infos)
        status.configure(text=texto_status)
        atualizar_selo()
        sincronizar_numeros()
        # Refresh forçado: item corrigido some da lista na hora,
        # sem esperar salvar (relato de Elvis, 20/12/2026).
        mensagens.update_idletasks()
        app.update_idletasks()

    def localizar(pr):
        editor.tag_remove("destaque", "1.0", "end")
        if pr.get("linha"):
            inicio = f"{pr['linha']}.0"
            editor.tag_add("destaque", inicio, f"{pr['linha']}.end")
            # Rola para a linha do erro ficar visível com contexto acima
            total = max(int(editor.index("end-1c").split(".")[0]), 1)
            editor.yview_moveto(max(0.0, (pr["linha"] - 6) / total))
            editor.see(inicio)
            editor.mark_set("insert", inicio)
            editor.focus_set()
            sincronizar_numeros()
            return
        busca = pr.get("busca") or ""
        if not busca:
            return
        pos = editor.search(busca, "1.0", stopindex="end")
        if pos:
            editor.tag_add("destaque", pos, f"{pos}+{len(busca)}c")
            editor.see(pos)
            editor.mark_set("insert", pos)
            editor.focus_set()

    def problema_selecionado():
        sel = mensagens.selection()
        if not sel or not sel[0].isdigit():
            return None
        indice = int(sel[0])
        return estado["problemas"][indice] if indice < len(estado["problemas"]) else None

    def aplicar_valor_livre(todos=False):
        pr = problema_selecionado()
        valor = valor_livre.get().strip()
        if not pr or not pr.get("campo"):
            messagebox.showinfo("DecValidador",
                                "Selecione um erro de campo na lista.")
            return
        if not valor:
            messagebox.showinfo("DecValidador", "Escreva o valor primeiro.")
            return
        campo = pr["campo"]
        texto = texto_editor()
        linhas = texto.splitlines(True)
        # Tag respeita o tipo: CNPJ (14 dígitos) vira cnpjExecutante,
        # CPF (11) cpfExecutante, outro código codigonaOperadora.
        digitos = re.sub(r"\D", "", valor)
        def cpf_valido(d):
            if len(d) != 11 or len(set(d)) == 1:
                return False
            for pos in (9, 10):
                soma = sum(int(d[i]) * (pos + 1 - i) for i in range(pos))
                if (soma * 10) % 11 % 10 != int(d[pos]):
                    return False
            return True
        def cnpj_valido(d):
            if len(d) != 14 or len(set(d)) == 1:
                return False
            for pos, pesos in ((12, [5,4,3,2,9,8,7,6,5,4,3,2]),
                               (13, [6,5,4,3,2,9,8,7,6,5,4,3,2])):
                soma = sum(int(d[i]) * pesos[i] for i in range(pos))
                resto = soma % 11
                if (0 if resto < 2 else 11 - resto) != int(d[pos]):
                    return False
            return True
        nova_tag = campo
        if campo in ("codigonaOperadora", "cnpjExecutante", "cpfExecutante",
                     "codigoPrestadorNaOperadora"):
            if len(digitos) == 14:
                if not cnpj_valido(digitos):
                    messagebox.showerror(
                        "DecValidador",
                        f"{valor} tem 14 dígitos mas o dígito verificador "
                        "de CNPJ não confere. Confira o número — não "
                        "apliquei nada.")
                    return
                nova_tag, valor = "cnpjExecutante", digitos
            elif len(digitos) == 11:
                if not cpf_valido(digitos):
                    messagebox.showerror(
                        "DecValidador",
                        f"{valor} tem 11 dígitos mas o dígito verificador "
                        "de CPF não confere. Confira o número — não "
                        "apliquei nada.")
                    return
                nova_tag, valor = "cpfExecutante", digitos
            else:
                nova_tag = "codigonaOperadora"
        linha_alvo = pr.get("linha")
        if todos:
            novo, n = re.subn(
                r"<(\w+:)?" + campo + r"(\s[^>]*)?>[^<]*</(\w+:)?" + campo + r">",
                lambda m: f"<{m.group(1) or ''}{nova_tag}>{valor}"
                          f"</{m.group(3) or ''}{nova_tag}>",
                texto)
            # Inserir também onde o campo falta (ex.: cada guia sem
            # codigoPrestadorNaOperadora): antes de nomeContratado
            # dentro de contratadoExecutante que ainda não tem o campo.
            inseridos = 0
            if campo in ("codigoPrestadorNaOperadora", "codigonaOperadora",
                         "cnpjExecutante", "cpfExecutante"):
                linhas2 = novo.splitlines(True)
                saida = []
                dentro_executante = False
                bloco_tem_campo = False
                bloco = []
                for linha in linhas2:
                    if "<ans:contratadoExecutante>" in linha or \
                            "<contratadoExecutante>" in linha:
                        dentro_executante = True
                        bloco = [linha]
                        bloco_tem_campo = False
                        continue
                    if dentro_executante:
                        bloco.append(linha)
                        if campo in linha or "codigoPrestadorNaOperadora" in linha \
                                or "codigonaOperadora" in linha:
                            bloco_tem_campo = True
                        if "</ans:contratadoExecutante>" in linha or \
                                "</contratadoExecutante>" in linha:
                            if not bloco_tem_campo:
                                recuo = "            "
                                for j, bl in enumerate(bloco):
                                    if "nomeContratado" in bl:
                                        recuo = bl[:len(bl) - len(bl.lstrip())]
                                        bloco.insert(
                                            j, f"{recuo}<ans:{nova_tag}>"
                                               f"{valor}</ans:{nova_tag}>\n")
                                        inseridos += 1
                                        break
                            saida.extend(bloco)
                            dentro_executante = False
                        continue
                    saida.append(linha)
                if dentro_executante:
                    saida.extend(bloco)
                novo = "".join(saida)
            if campo == "nomeContratadoSolicitante":
                novo = re.sub(
                    r"[ \t]*<(\w+:)?nomeContratado(\s[^>]*)?>[^<]*"
                    r"</(\w+:)?nomeContratado>\n?", "", novo)
            if not n and not inseridos:
                messagebox.showerror("DecValidador",
                                     f"Não achei {campo} no editor.")
                return
            n += inseridos
            novo, h = _recalcular_hash_texto(novo)
            definir_texto(novo)
            estado["alterado"] = True
            analisar_e_mostrar(
                f"{nova_tag} preenchido em {n} ocorrência(s) com {valor}. "
                f"Hash recalculado: {h} (ainda não salvo)")
            return
        if linha_alvo and 1 <= linha_alvo <= len(linhas):
            linhas[linha_alvo - 1] = re.sub(
                r"<(\w+:)?" + campo + r"(\s[^>]*)?>[^<]*</(\w+:)?" + campo + r">",
                lambda m: f"<{m.group(1) or ''}{nova_tag}>{valor}"
                          f"</{m.group(3) or ''}{nova_tag}>",
                linhas[linha_alvo - 1], count=1)
            novo = "".join(linhas)
        else:
            novo = re.sub(
                r"<(\w+:)?" + campo + r"(\s[^>]*)?>[^<]*</(\w+:)?" + campo + r">",
                lambda m: f"<{m.group(1) or ''}{nova_tag}>{valor}"
                          f"</{m.group(3) or ''}{nova_tag}>",
                texto, count=1)
        if novo == texto:
            messagebox.showerror("DecValidador",
                                 f"Não achei a linha de {campo} no editor.")
            return
        novo, h = _recalcular_hash_texto(novo)
        definir_texto(novo)
        estado["alterado"] = True
        analisar_e_mostrar(
            f"{nova_tag} preenchido com {valor}. Hash recalculado: {h} "
            "(ainda não salvo)")

    def mostrar_dominio(pr):
        """Mostra no painel da direita a tabela de domínio do campo do
        erro selecionado (ou a orientação de como resolver)."""
        estado["dominio"] = None
        botao_dom.definir_habilitado(False)
        botao_dom_todos.definir_texto("✔ Preencher para todos (0)")
        botao_dom_todos.definir_habilitado(False)
        lista_dom.delete(0, "end")
        for filho in quadro_consertos.winfo_children():
            filho.destroy()
        for rotulo, acao_conserto in (pr or {}).get("consertos") or []:
            _b = botao(quadro_consertos, "🔧 " + rotulo,
                       lambda a=acao_conserto: aplicar_conserto(a),
                       AZUL, "#ffffff", False, largura_max=392)
            _b.pack(anchor="w", pady=(0, 4))
            _b.bind("<MouseWheel>", _rolar_painel_dom)
        tela_dom.yview_moveto(0)  # trocar de erro volta a barrinha ao topo
        campo = (pr or {}).get("campo")
        valor_livre.delete(0, "end")
        if pr and campo and campo not in DOMINIOS:
            titulo_dom.configure(text=f"Campo {campo}")
            orientacao_dom.configure(
                text="Escreva o valor certo no campo abaixo e clique em "
                     "'Aplicar valor escrito'. Se for CNPJ (14 dígitos) a "
                     "tag vira cnpjExecutante; CPF (11) vira cpfExecutante; "
                     "outro código fica codigonaOperadora.")
        if pr and campo == "versaoPadrao" and pr["acao"] == "inserir_versao":
            estado["dominio"] = {"campo": campo, "pr": pr,
                                 "valores": [(v, "versão do padrão TISS")
                                             for v in VERSOES]}
            titulo_dom.configure(text="Versão do padrão TISS")
            orientacao_dom.configure(
                text="Escolha a versão: a linha é inserida no cabeçalho e o "
                     "arquivo passa a ser validado nela.")
        elif pr and pr.get("dominio_valores"):
            estado["dominio"] = {"campo": campo, "pr": pr,
                                 "valores": list(pr["dominio_valores"])}
            titulo_dom.configure(
                text=pr.get("dominio_titulo") or "Tabela de domínio")
            orientacao_dom.configure(
                text=pr.get("orientacao") or
                f"Pesquise e clique no valor certo de {campo}.")
        elif pr and campo in DOMINIOS:
            estado["dominio"] = {"campo": campo, "pr": pr,
                                 "valores": list(DOMINIOS[campo]["valores"].items())}
            titulo_dom.configure(text=DOMINIOS[campo]["tabela"])
            if pr["acao"] == "inserir_regime":
                orientacao_dom.configure(
                    text="Escolha o regime: a linha regimeAtendimento é "
                         "inserida já preenchida em cada guia sem regime.")
            elif pr.get("orientacao"):
                orientacao_dom.configure(text=pr["orientacao"])
            else:
                orientacao_dom.configure(
                    text=f"Pesquise e clique no valor certo de {campo}: o "
                         "campo é preenchido na linha certa e o erro some.")
        else:
            titulo_dom.configure(text="Tabela de domínio")
            orientacao_dom.configure(
                text=(pr or {}).get("orientacao") or
                "Selecione um erro de campo com tabela de domínio (CBOS, "
                "tipoAtendimento...) que os valores aparecem aqui.")
            busca_dom.configure(state="disabled")
            return
        # Quantas ocorrências o "Preencher para todos" atinge: mesmo
        # campo com falta, vazio ou valor inválido (todas as guias).
        n_todos = contar_ocorrencias_dominio(
            texto_editor(), pr, estado["problemas"],
            versao_validacao=(estado.get("resumo") or {}).get(
                "versao_validacao"),
            versao_destino=versao.get())
        estado["dominio"]["todos_n"] = n_todos
        botao_dom.definir_habilitado(True)
        botao_dom_todos.definir_texto(
            f"✔ Preencher para todos ({n_todos})")
        botao_dom_todos.definir_habilitado(n_todos > 0)
        orientacao_dom.configure(
            text=orientacao_dom.cget("text")
            + f" 'Preencher' altera só esta ocorrência; 'Preencher para "
              f"todos ({n_todos})' aplica o valor escolhido em "
              f"{n_todos} ocorrência(s) de {campo} com falta, vazio, "
              "valor inválido ou fora de sequência, em todas as guias.")
        busca_dom.configure(state="normal")
        busca_dom.delete(0, "end")
        filtrar_dominio()

    def filtrar_dominio(_evento=None):
        dom = estado.get("dominio")
        lista_dom.delete(0, "end")
        if not dom:
            return
        termo = sem_acento(busca_dom.get()).strip()
        dom["filtrados"] = [(c, d) for c, d in dom["valores"]
                            if not termo or termo in sem_acento(c)
                            or termo in sem_acento(d)]
        for codigo, descricao in dom["filtrados"]:
            lista_dom.insert("end", f"{codigo} — {descricao}")
        if dom["filtrados"]:
            lista_dom.selection_set(0)

    def aplicar_valor_dominio(_evento=None, todos=False):
        dom = estado.get("dominio")
        sel = lista_dom.curselection()
        if not dom or not sel or not dom.get("filtrados"):
            messagebox.showinfo(
                "DecValidador",
                "Selecione um erro com tabela de domínio e um valor da lista.")
            return
        codigo, descricao = dom["filtrados"][sel[0]]
        pr, campo = dom["pr"], dom["campo"]
        try:
            if todos:
                novo, n_aplicados, descricao_acao = \
                    aplicar_valor_dominio_todos(
                        texto_editor(), pr, codigo, estado["problemas"],
                        versao_destino=versao.get(),
                        versao_validacao=(estado.get("resumo") or {}).get(
                            "versao_validacao"))
                if not n_aplicados:
                    messagebox.showinfo("DecValidador", descricao_acao)
                    return
            else:
                if pr.get("dominio_acao"):
                    acao = pr["dominio_acao"].replace("{valor}", codigo)
                elif pr["acao"] == "inserir_regime":
                    # Um só: insere numa guia; todos: botão ao lado
                    acao = f"inserir_regime_um_valor:{codigo}"
                elif pr["acao"] == "inserir_versao":
                    acao = f"inserir_versao_valor:{codigo}"
                else:
                    acao = (f"preencher_campo:{campo}:"
                            f"{pr.get('ocorrencia') or 0}:{codigo}")
                novo, descricao_acao = aplicar_acao(
                    texto_editor(), acao, versao.get())
                n_aplicados = 1
        except Exception as e:
            messagebox.showerror("DecValidador", f"Não consegui preencher: {e}")
            return
        definir_texto(novo)
        estado["alterado"] = True
        if pr["acao"] == "inserir_versao":
            estado["versao_validacao"] = None  # valida na versão inserida
        analisar_e_mostrar(descricao_acao + " (ainda não salvo)")
        mostrar_dominio(None)
        orientacao_dom.configure(
            text=f"{campo} preenchido com {codigo} — {descricao}"
            + (f" em {n_aplicados} ocorrência(s)." if todos else ".")
            + " Selecione outro erro para resolver o próximo.")

    def aplicar_conserto(acao):
        try:
            novo, descricao = aplicar_acao(texto_editor(), acao, versao.get())
        except Exception as e:
            messagebox.showerror("DecValidador",
                                 f"Não consegui aplicar o conserto: {e}")
            return
        definir_texto(novo)
        estado["alterado"] = True
        analisar_e_mostrar(descricao + " (ainda não salvo)")
        mostrar_dominio(None)
        pos = editor.search("PREENCHER", "1.0", stopindex="end")
        if pos:
            editor.tag_add("destaque", pos, f"{pos}+9c")
            editor.tag_add("sel", pos, f"{pos}+9c")
            editor.see(pos)
            editor.mark_set("insert", pos)
            editor.focus_set()

    busca_dom.bind("<KeyRelease>", filtrar_dominio)
    lista_dom.bind("<Double-1>", aplicar_valor_dominio)
    lista_dom.bind("<Return>", aplicar_valor_dominio)

    def ao_clicar_mensagem(_evento=None):
        pr = problema_selecionado()
        if pr:
            nivel = {"erro": "ERRO", "aviso": "Aviso",
                     "info": "Info"}.get(pr["nivel"], pr["nivel"])
            linha = f" (linha {pr['linha']})" if pr.get("linha") else ""
            correcao = (f"\nCorreção disponível: {pr['rotulo_acao']}"
                        if pr["rotulo_acao"] else "")
            explicacao = (f"\nExplicação: {pr['explicacao']}"
                          if pr.get("explicacao") else "")
            fundo_detalhe = {"erro": VERMELHO_FUNDO, "aviso": AMARELO_FUNDO,
                             "info": AZUL_CLARO}.get(pr["nivel"], AZUL_CLARO)
            definir_detalhe(
                f"{nivel}{linha}: {pr['mensagem']}{explicacao}{correcao}",
                fundo_detalhe)
            mostrar_dominio(pr)
            localizar(pr)
    mensagens.bind("<<TreeviewSelect>>", ao_clicar_mensagem)
    def ao_clicar_corrigir(evento):
        # Botão "Corrigir" do lado direito de cada mensagem, como no
        # concorrente: clicar na coluna da direita corrige direto.
        if mensagens.identify_column(evento.x) != "#4":
            return
        item = mensagens.identify_row(evento.y)
        if not item:
            return
        mensagens.selection_set(item)
        mensagens.focus(item)
        # Direto pelo item clicado (21/12/2026): a seleção ainda
        # mudava depois do clique e o corrigir agia na linha errada
        # ou em nenhuma. Agora age igual ao Corrigir selecionado.
        pr = (estado["problemas"][int(item)]
              if item.isdigit()
              and int(item) < len(estado["problemas"]) else None)
        if pr and pr["acao"]:
            status.configure(text="Corrigindo: " + (pr["rotulo_acao"] or ""))
            corrigir_selecionado()
        elif pr:
            status.configure(
                text="Este item não tem correção automática: corrija "
                     "no editor e clique em Recalcular erros.")
    mensagens.bind("<ButtonRelease-1>", ao_clicar_corrigir, add="+")
    # Duplo clique: posiciona o editor na linha do erro (rola, cursor, destaque)
    mensagens.bind("<Double-1>", ao_clicar_mensagem)

    def corrigir_selecionado():
        pr = problema_selecionado()
        if not pr:
            messagebox.showinfo("DecValidador", "Selecione primeiro uma mensagem da lista.")
            return
        if not pr["acao"]:
            messagebox.showinfo("DecValidador",
                                "Este item não tem correção automática segura. "
                                "Corrija direto no editor e clique em 'Recalcular erros'.")
            localizar(pr)
            return
        try:
            novo, descricao = aplicar_acao(texto_editor(), pr["acao"], versao.get())
        except Exception as e:
            messagebox.showerror("DecValidador", f"Não consegui aplicar a correção: {e}")
            return
        definir_texto(novo)
        estado["alterado"] = True
        if pr["acao"] == "converter":
            estado["versao_validacao"] = versao.get()
        # Reanalisa já: a linha do erro consertado some e o selo atualiza
        analisar_e_mostrar(descricao + " (ainda não salvo)")
        pos = editor.search("PREENCHER", "1.0", stopindex="end")
        if pos:  # campo inserido para preencher fica destacado e selecionado
            editor.tag_add("destaque", pos, f"{pos}+9c")
            editor.tag_add("sel", pos, f"{pos}+9c")
            editor.see(pos)
            editor.mark_set("insert", pos)
            editor.focus_set()

    def abrir(caminho=None):
        caminhos = [caminho] if caminho else list(
            filedialog.askopenfilenames(
                title="Abrir arquivo(s) TISS — pode selecionar vários",
                filetypes=[("Arquivos TISS", "*.xml *.zip"),
                           ("Todos", "*.*")]))
        if not caminhos:
            return
        guardar_aba_atual()
        for caminho in caminhos:
            try:
                texto, nome = ler_arquivo(caminho)
            except Exception as e:
                messagebox.showerror("DecValidador",
                                     f"Não consegui abrir {caminho}: {e}")
                continue
            abas_abertas.append({"caminho": caminho, "nome": nome,
                                 "texto": texto, "alterado": False,
                                 "versao_validacao": None})
        if not abas_abertas:
            return
        aba_atual[0] = len(abas_abertas) - 1
        aba = abas_abertas[aba_atual[0]]
        estado["caminho"] = aba["caminho"]
        estado["nome"] = aba["nome"]
        estado["versao_validacao"] = None
        estado["info_sequencial"] = None
        app.title(f"DecValidador {VERSAO_PROGRAMA} - [{aba['nome']}]")
        definir_texto(aba["texto"])
        redesenhar_abas()
        analisar_e_mostrar(
            f"Arquivo {aba['nome']} aberto e analisado "
            f"({len(abas_abertas)} aba(s) aberta(s)).")

    def preparar_para_salvar():
        """Antes de gravar (Salvar e Salvar como): implanta o
        sequencialItem onde falta/repetido/fora de ordem e recalcula
        o hash por último, igual ao abrir/converter."""
        texto, descricao = normalizar_sequencial_item(
            texto_editor(), versao.get())
        if descricao:
            texto, _h = _recalcular_hash_texto(texto)
            definir_texto(texto)
        return descricao

    def salvar_mesmo():
        caminho = estado.get("caminho")
        if not caminho or not texto_editor().strip():
            messagebox.showinfo("DecValidador",
                                "Abra um arquivo primeiro.")
            return
        erros = sum(1 for pr in estado["problemas"]
                    if pr["nivel"] == "erro")
        if erros and not messagebox.askyesno(
                "DecValidador",
                f"Ainda há {erros} erro(s). Salvar mesmo assim em "
                f"{estado['nome']}?"):
            return
        preparar_para_salvar()
        with open(caminho, "wb") as f:
            f.write(texto_editor().encode("iso-8859-1", "replace"))
        estado["alterado"] = False
        guardar_aba_atual()
        redesenhar_abas()
        analisar_e_mostrar(f"Salvo em {caminho}")

    def salvar():
        if not texto_editor().strip():
            messagebox.showinfo("DecValidador", "Não há arquivo aberto para salvar.")
            return
        base = os.path.splitext(estado["nome"] or "arquivo_tiss")[0]
        base = re.sub(r"_v\d+\.\d+\.\d+$", "", base)
        sugestao = f"{base}_v{versao.get()}.xml"
        caminho = filedialog.asksaveasfilename(
            title="Salvar arquivo TISS", defaultextension=".xml",
            initialfile=sugestao, filetypes=[("XML TISS", "*.xml"), ("Todos", "*.*")])
        if not caminho:
            return
        erros = sum(1 for pr in estado["problemas"] if pr["nivel"] == "erro")
        if erros and not messagebox.askyesno(
                "DecValidador",
                f"Ainda há {erros} erro(s) na lista de mensagens. Salvar mesmo assim?"):
            return
        preparar_para_salvar()
        with open(caminho, "wb") as f:
            f.write(texto_editor().encode("iso-8859-1", "replace"))
        estado["caminho"] = caminho
        estado["nome"] = os.path.basename(caminho)
        estado["alterado"] = False
        app.title(f"DecValidador {VERSAO_PROGRAMA} - [{estado['nome']}]")
        analisar_e_mostrar(f"Salvo em {caminho}")

    def converter():
        if not texto_editor().strip():
            return
        try:
            novo, descricao = aplicar_acao(texto_editor(), "converter", versao.get())
        except Exception as e:
            messagebox.showerror("DecValidador", f"Não consegui converter: {e}")
            return
        definir_texto(novo)
        estado["alterado"] = True
        estado["versao_validacao"] = versao.get()  # revalida na versão nova
        analisar_e_mostrar(descricao + " (ainda não salvo)")

    def recalcular():
        if not texto_editor().strip():
            return
        try:
            novo, descricao = aplicar_acao(texto_editor(), "recalcular_hash", versao.get())
        except Exception as e:
            messagebox.showerror("DecValidador",
                                 f"Não consegui recalcular o hash (XML inválido?): {e}")
            return
        definir_texto(novo)
        estado["alterado"] = True
        analisar_e_mostrar(descricao + " (ainda não salvo)")

    def abrir_lista_guias():
        """Lista das guias alinhadas em valores, como no concorrente:
        ordem, tipo, número, valor, carteira e situação de cada guia,
        para enxergar de relance qual guia está incoerente."""
        texto = texto_editor()
        if not texto.strip():
            messagebox.showinfo("DecValidador", "Abra um arquivo primeiro.")
            return
        try:
            root = ET.fromstring(texto.encode("iso-8859-1", "replace"))
        except ET.ParseError:
            messagebox.showerror("DecValidador", "XML inválido: corrija e recalcule.")
            return
        guias = [e for e in root.iter() if local(e.tag) in TIPOS_GUIA]
        valores = somar_valores(root)["detalhe"]
        janela_guias = tk.Toplevel(app)
        janela_guias.title(f"DecValidador {VERSAO_PROGRAMA} — Guias do arquivo")
        janela_guias.configure(bg=FUNDO)
        janela_guias.geometry("980x520")
        janela_guias.minsize(820, 380)
        janela_guias.columnconfigure(0, weight=1)
        janela_guias.rowconfigure(1, weight=1)
        tk.Label(janela_guias, text="Guias do arquivo",
                 font=("Segoe UI", 14, "bold"), fg=AZUL, bg=FUNDO,
                 anchor="w").grid(row=0, column=0, sticky="ew",
                                  padx=12, pady=(10, 4))
        quadro = cartao(janela_guias)
        quadro.grid(row=1, column=0, sticky="nsew", padx=12, pady=6)
        quadro.columnconfigure(0, weight=1)
        quadro.rowconfigure(0, weight=1)
        colunas = ("ordem", "tipo", "numero", "valor", "carteira",
                   "nome", "situacao")
        lista = ttk.Treeview(quadro, columns=colunas, show="headings",
                             selectmode="browse")
        for coluna, rotulo, largura, ancora in [
                ("ordem", "Ordem", 60, "center"),
                ("tipo", "Tipo de guia", 130, "w"),
                ("numero", "Número da guia", 150, "w"),
                ("valor", "Valor total", 110, "e"),
                ("carteira", "Número da carteira", 190, "w"),
                ("nome", "Beneficiário", 220, "w"),
                ("situacao", "Situação", 150, "w")]:
            lista.heading(coluna, text=rotulo)
            lista.column(coluna, width=largura, anchor=ancora)
        lista.grid(row=0, column=0, sticky="nsew")
        rolagem = tk.Scrollbar(quadro, orient="vertical",
                               command=lista.yview)
        rolagem.grid(row=0, column=1, sticky="ns")
        lista.configure(yscrollcommand=rolagem.set)
        lista.tag_configure("erro", foreground=VERMELHO,
                            background=VERMELHO_FUNDO)
        lista.tag_configure("ok", foreground=VERDE)
        total = Decimal("0")
        for i, guia in enumerate(guias):
            detalhe = valores[i] if i < len(valores) else {}
            valor = detalhe.get("informado")
            if valor is None:
                valor = detalhe.get("somado") or Decimal("0")
            total += valor
            numero = texto_de(guia, "numeroGuiaPrestador") or "?"
            erros_guia = sum(
                1 for pr in estado["problemas"]
                if pr["nivel"] == "erro"
                and f"[Guia: {numero}]" in pr["mensagem"])
            divergente = bool(detalhe.get("diferenca"))
            situacao = (f"{erros_guia} erro(s)" if erros_guia else
                        "Valor divergente" if divergente else "OK")
            nome = texto_de(guia, "nomeBeneficiario") or \
                "(indisponível a partir do TISS 4.00.00)"
            lista.insert("", "end", values=(
                i + 1, TIPOS_GUIA[local(guia.tag)], numero,
                fmt_brl(valor).replace("R$ ", ""),
                texto_de(guia, "numeroCarteira") or "", nome, situacao),
                tags=("erro" if erros_guia or divergente else "ok",))
        def editar_guia(_evento=None):
            sel = lista.selection()
            if not sel:
                messagebox.showinfo("DecValidador",
                                    "Selecione uma guia da lista.")
                return
            indice = lista.index(sel[0])
            guia = guias[indice]
            campos = [
                ("Número da guia", "numeroGuiaPrestador"),
                ("Número da carteira", "numeroCarteira"),
                ("Número guia operadora", "numeroGuiaOperadora"),
                ("Data autorização (AAAA-MM-DD)", "dataAutorizacao"),
                ("Senha", "senha"),
                ("Validade da senha (AAAA-MM-DD)", "validadeSenha"),
                ("Regime de atendimento (código)", "regimeAtendimento"),
                ("Tipo de atendimento (código)", "tipoAtendimento"),
                ("Caráter do atendimento (código)", "caraterAtendimento"),
                ("Indicação de acidente (código)", "indicacaoAcidente"),
                ("Tipo de consulta (código)", "tipoConsulta"),
                ("Data da solicitação (AAAA-MM-DD)", "dataSolicitacao"),
                ("Data do atendimento (AAAA-MM-DD)", "dataAtendimento"),
                ("Atendimento RN (S/N)", "atendimentoRN"),
                ("CBOS do executante", "codigoCBOS"),
                ("Conselho profissional (código)", "conselhoProfissional"),
                ("Número do conselho", "numeroConselhoProfissional"),
                ("UF do conselho", "UF"),
                ("Grau de participação (código)", "grauPart"),
            ]
            janela_ed = tk.Toplevel(janela_guias)
            janela_ed.title("Edição de guia")
            janela_ed.configure(bg=FUNDO)
            janela_ed.geometry("980x700")
            janela_ed.columnconfigure(1, weight=1)
            tk.Label(janela_ed,
                     text="Altere os dados e clique em Salvar — não "
                          "precisa gerar o arquivo de novo.",
                     font=("Segoe UI", 10), fg=ROTULO, bg=FUNDO,
                     wraplength=480, justify="left").grid(
                         row=0, column=0, columnspan=2, sticky="ew",
                         padx=14, pady=(12, 8))
            entradas = {}
            for i, (rotulo, campo) in enumerate(campos):
                tk.Label(janela_ed, text=rotulo,
                         font=("Segoe UI", 8, "bold"), fg=ROTULO,
                         bg=FUNDO, anchor="w").grid(
                             row=i + 1, column=0, sticky="w",
                             padx=(14, 8), pady=5)
                atual = texto_de(guia, campo) or ""
                # Campo com tabela de domínio vira lista só com os
                # códigos válidos (CBOS, regime, tipo...): escolher,
                # não digitar — evita erro (pedido de Elvis 20/12).
                dominio = DOMINIOS.get(campo)
                if campo == "atendimentoRN":
                    dominio = {"valores": {"S": "Sim", "N": "Não"}}
                if dominio:
                    opcoes = [f"{c} - {d}" for c, d in
                              dominio["valores"].items()]
                    entrada = ttk.Combobox(janela_ed, values=opcoes,
                                           font=("Segoe UI", 9),
                                           state="readonly")
                    for op in opcoes:
                        if op.split(" - ")[0] == atual:
                            entrada.set(op)
                            break
                    entrada.get_codigo = lambda e=entrada: \
                        e.get().split(" - ")[0] if e.get() else ""
                else:
                    entrada = tk.Entry(janela_ed, font=("Segoe UI", 9),
                                       relief="solid", bd=1)
                    entrada.insert(0, atual)
                    entrada.get_codigo = entrada.get
                entrada.grid(row=i + 1, column=1, sticky="ew",
                             padx=(0, 14), pady=2, ipady=2)
                entradas[campo] = entrada
                if campo.startswith("data") or campo == "validadeSenha":
                    def abrir_calendario(entrada=entrada):
                        import calendar as _cal
                        from datetime import date as _date
                        jan = tk.Toplevel(janela_ed)
                        jan.title("Escolher data")
                        jan.configure(bg=FUNDO)
                        hoje = _date.today()
                        estado_cal = {"ano": hoje.year, "mes": hoje.month}
                        titulo_cal = tk.Label(jan, font=("Segoe UI", 11,
                                                         "bold"),
                                              fg=AZUL, bg=FUNDO)
                        titulo_cal.grid(row=0, column=1, columnspan=5,
                                        pady=6)
                        def desenhar_cal():
                            for w in jan.grid_slaves():
                                if int(w.grid_info()["row"]) >= 2:
                                    w.destroy()
                            meses = ["", "Janeiro", "Fevereiro", "Março",
                                     "Abril", "Maio", "Junho", "Julho",
                                     "Agosto", "Setembro", "Outubro",
                                     "Novembro", "Dezembro"]
                            titulo_cal.configure(
                                text=f"{meses[estado_cal['mes']]} "
                                     f"{estado_cal['ano']}")
                            for j, d in enumerate(
                                    ["Seg", "Ter", "Qua", "Qui", "Sex",
                                     "Sáb", "Dom"]):
                                tk.Label(jan, text=d,
                                         font=("Segoe UI", 8, "bold"),
                                         fg=ROTULO, bg=FUNDO).grid(
                                             row=1, column=j, padx=3)
                            semanas = _cal.monthcalendar(
                                estado_cal["ano"], estado_cal["mes"])
                            for r, semana in enumerate(semanas):
                                for j, dia in enumerate(semana):
                                    if not dia:
                                        continue
                                    def escolher(dia=dia):
                                        entrada.delete(0, "end")
                                        entrada.insert(
                                            0, f"{estado_cal['ano']:04d}-"
                                               f"{estado_cal['mes']:02d}-"
                                               f"{dia:02d}")
                                        jan.destroy()
                                    botao(jan, str(dia), escolher,
                                          VERDE if (dia == hoje.day and
                                                    estado_cal["mes"] ==
                                                    hoje.month and
                                                    estado_cal["ano"] ==
                                                    hoje.year) else CARTAO,
                                          "#ffffff" if dia == hoje.day
                                          else AZUL, True,
                                          largura_fixa=38,
                                          altura_fixa=28).grid(
                                              row=r + 2, column=j,
                                              padx=2, pady=2)
                        def navegar(delta):
                            estado_cal["mes"] += delta
                            if estado_cal["mes"] < 1:
                                estado_cal["mes"] = 12
                                estado_cal["ano"] -= 1
                            if estado_cal["mes"] > 12:
                                estado_cal["mes"] = 1
                                estado_cal["ano"] += 1
                            desenhar_cal()
                        botao(jan, "◀", lambda: navegar(-1), CARTAO, AZUL,
                              True, largura_fixa=38, altura_fixa=28).grid(
                                  row=0, column=0, pady=6)
                        botao(jan, "▶", lambda: navegar(1), CARTAO, AZUL,
                              True, largura_fixa=38, altura_fixa=28).grid(
                                  row=0, column=6, pady=6)
                        desenhar_cal()
                    botao(janela_ed, "📅", abrir_calendario, CARTAO, AZUL,
                          True, largura_fixa=40,
                          altura_fixa=26).grid(row=i + 1, column=1,
                                               sticky="e", padx=(0, 18))
            # Itens da guia: procedimentos, materiais, medicamentos,
            # taxas — editar código/qtd/valor/descrição ou remover.
            itens_guia = [e for e in guia.iter()
                          if local(e.tag) in ("procedimentoExecutado", "despesa")]
            itens_editados = {}
            itens_removidos = set()
            tk.Label(janela_ed,
                     text="Itens da guia (procedimentos, materiais, "
                          "medicamentos e taxas)",
                     font=("Segoe UI", 9, "bold"), fg=AZUL, bg=FUNDO,
                     anchor="w").grid(row=0, column=2, columnspan=2,
                                      sticky="ew", padx=14, pady=(12, 4))
            lista_itens = tk.Listbox(janela_ed, font=("Segoe UI", 8),
                                     height=14, relief="solid", bd=1)
            lista_itens.grid(row=1, column=2, columnspan=2, rowspan=8,
                             sticky="nsew", padx=14, pady=2)
            def rotulo_item(e):
                cd = texto_de(e, "codigoDespesa")
                tipo_item = ({"01": "Gases", "02": "Medicamento",
                              "03": "Material", "05": "Diária",
                              "07": "Taxa/Aluguel", "08": "OPME"}.get(cd)
                             if cd else "Procedimento")
                return (f"{tipo_item} · cód. "
                        f"{texto_de(e, 'codigoProcedimento') or '?'} · "
                        f"qtd {texto_de(e, 'quantidadeExecutada') or '?'} · "
                        f"R$ {texto_de(e, 'valorTotal') or '?'} · "
                        f"{texto_de(e, 'descricaoProcedimento') or ''}")
            for e in itens_guia:
                lista_itens.insert("end", rotulo_item(e))
            campos_item = [("Código do item", "codigoProcedimento"),
                           ("Tabela", "codigoTabela"),
                           ("Quantidade", "quantidadeExecutada"),
                           ("Valor unitário", "valorUnitario"),
                           ("Valor total", "valorTotal"),
                           ("Descrição", "descricaoProcedimento")]
            entradas_item = {}
            for i, (rotulo, campo) in enumerate(campos_item):
                tk.Label(janela_ed, text=rotulo,
                         font=("Segoe UI", 8, "bold"), fg=ROTULO,
                         bg=FUNDO, anchor="w").grid(
                             row=9 + i, column=2, sticky="w",
                             padx=(14, 6), pady=2)
                entrada = tk.Entry(janela_ed, font=("Segoe UI", 9),
                                   relief="solid", bd=1)
                entrada.grid(row=9 + i, column=3, sticky="ew",
                             padx=(0, 14), pady=2, ipady=2)
                entradas_item[campo] = entrada
            def carregar_item(_evento=None):
                sel_i = lista_itens.curselection()
                if not sel_i:
                    return
                e = itens_guia[sel_i[0]]
                valores = itens_editados.get(sel_i[0], {})
                for _r, campo in campos_item:
                    entradas_item[campo].delete(0, "end")
                    entradas_item[campo].insert(
                        0, valores.get(campo, texto_de(e, campo) or ""))
            lista_itens.bind("<<ListboxSelect>>", carregar_item)
            def aplicar_item():
                sel_i = lista_itens.curselection()
                if not sel_i:
                    messagebox.showinfo("DecValidador",
                                        "Selecione um item da lista.")
                    return
                i = sel_i[0]
                itens_editados[i] = {
                    campo: entradas_item[campo].get().strip()
                    for _r, campo in campos_item}
                itens_removidos.discard(i)
                lista_itens.delete(i)
                lista_itens.insert(
                    i, "✏ " + rotulo_item(itens_guia[i]) + " (editado)")
                lista_itens.selection_set(i)
            def remover_item():
                sel_i = lista_itens.curselection()
                if not sel_i:
                    messagebox.showinfo("DecValidador",
                                        "Selecione um item da lista.")
                    return
                i = sel_i[0]
                itens_removidos.add(i)
                itens_editados.pop(i, None)
                lista_itens.delete(i)
                lista_itens.insert(
                    i, "🗑 " + rotulo_item(itens_guia[i]) + " (remover)")
                lista_itens.selection_set(i)
            quadro_itens = tk.Frame(janela_ed, bg=FUNDO)
            quadro_itens.grid(row=15, column=2, columnspan=2, sticky="ew",
                              padx=14, pady=6)
            botao(quadro_itens, "Aplicar no item", aplicar_item, AZUL,
                  "#ffffff", True, largura_fixa=150,
                  altura_fixa=32).pack(side="left", padx=(0, 8))
            botao(quadro_itens, "Remover item", remover_item, VERMELHO,
                  "#ffffff", True, largura_fixa=150,
                  altura_fixa=32).pack(side="left")
            if itens_guia:
                lista_itens.selection_set(0)
                carregar_item()
            def salvar_edicao():
                texto_atual = texto_editor()
                padrao_guias = "|".join(TIPOS_GUIA)
                blocos = list(re.finditer(
                    r"<(?:\w+:)?(?:" + padrao_guias + r")(?:\s[^>]*)?>.*?"
                    r"</(?:\w+:)?(?:" + padrao_guias + r")>",
                    texto_atual, flags=re.DOTALL))
                if indice >= len(blocos):
                    messagebox.showerror("DecValidador",
                                         "Guia não encontrada no editor.")
                    return
                m = blocos[indice]
                bloco = m.group(0)
                for _rotulo, campo in campos:
                    valor = entradas[campo].get_codigo().strip()
                    if re.search(r"<(?:\w+:)?" + campo + r"(?:\s[^>]*)?>",
                                 bloco):
                        bloco = re.sub(
                            r"(<(?:\w+:)?" + campo + r"(?:\s[^>]*)?>)[^<]*"
                            r"(</(?:\w+:)?" + campo + r">)",
                            lambda mm, v=valor: mm.group(1) + v + mm.group(2),
                            bloco, count=1)
                if itens_editados or itens_removidos:
                    contador = [0]
                    def tratar_item(mm):
                        i = contador[0]
                        contador[0] += 1
                        if i in itens_removidos:
                            return ""
                        trecho = mm.group(0)
                        for campo, valor in itens_editados.get(i, {}).items():
                            if valor and re.search(
                                    r"<(?:\w+:)?" + campo + r"(?:\s[^>]*)?>",
                                    trecho):
                                trecho = re.sub(
                                    r"(<(?:\w+:)?" + campo +
                                    r"(?:\s[^>]*)?>)[^<]*"
                                    r"(</(?:\w+:)?" + campo + r">)",
                                    lambda mmm, v=valor: mmm.group(1) + v + mmm.group(2),
                                    trecho, count=1)
                        return trecho
                    bloco = re.sub(
                        r"<(?:\w+:)?(?:procedimentoExecutado|despesa)"
                        r"(?:\s[^>]*)?>.*?"
                        r"</(?:\w+:)?(?:procedimentoExecutado|despesa)>",
                        tratar_item, bloco, flags=re.DOTALL)
                novo = texto_atual[:m.start()] + bloco + texto_atual[m.end():]
                # Totais acompanham os itens editados/removidos
                try:
                    root_tmp = ET.fromstring(
                        novo.encode("iso-8859-1", "replace"))
                    guias_tmp = [e for e in root_tmp.iter()
                                 if local(e.tag) in TIPOS_GUIA]
                    esperado = componentes_esperados(guias_tmp[indice])
                    valores_tot = dict(esperado)
                    valores_tot["valorTotalGeral"] = sum(
                        esperado.values(), Decimal("0"))
                    blocos_tmp = list(re.finditer(
                        r"<(?:\w+:)?(?:" + padrao_guias + r")(?:\s[^>]*)?>.*?"
                        r"</(?:\w+:)?(?:" + padrao_guias + r")>",
                        novo, flags=re.DOTALL))
                    mm = blocos_tmp[indice]
                    bloco_tmp = mm.group(0)
                    for campo_tot, valor_tot in valores_tot.items():
                        bloco_tmp = re.sub(
                            r"(<(?:\w+:)?" + campo_tot + r"(?:\s[^>]*)?>)[^<]*"
                            r"(</(?:\w+:)?" + campo_tot + r">)",
                            lambda mmm, v=valor_tot: mmm.group(1) + fmt_valor_xml(v) + mmm.group(2),
                            bloco_tmp, count=1)
                    novo = novo[:mm.start()] + bloco_tmp + novo[mm.end():]
                except Exception:
                    pass
                novo, h = _recalcular_hash_texto(novo)
                definir_texto(novo)
                estado["alterado"] = True
                janela_ed.destroy()
                janela_guias.destroy()
                analisar_e_mostrar(
                    f"Guia {indice + 1} alterada e hash recalculado: {h} "
                    "(ainda não salvo)")
            quadro_ed = tk.Frame(janela_ed, bg=FUNDO)
            quadro_ed.grid(row=len(campos) + 1, column=0, columnspan=2,
                           sticky="ew", padx=14, pady=12)
            botao(quadro_ed, "💾 Salvar", salvar_edicao, VERDE,
                  "#ffffff", True, largura_fixa=150,
                  altura_fixa=36).pack(side="left", padx=(0, 8))
            botao(quadro_ed, "Cancelar", janela_ed.destroy, CARTAO,
                  AZUL, False, largura_fixa=130,
                  altura_fixa=36).pack(side="left")
        lista.bind("<Double-1>", editar_guia)
        quadro_botoes_guias = tk.Frame(janela_guias, bg=FUNDO)
        quadro_botoes_guias.grid(row=2, column=0, sticky="ew",
                                 padx=12, pady=(4, 0))
        botao(quadro_botoes_guias, "✏ Editar guia",
              editar_guia, LARANJA, "#ffffff", True,
              largura_fixa=170, altura_fixa=34).pack(side="left", padx=(0, 8))
        def remover_guia():
            sel = lista.selection()
            if not sel:
                messagebox.showinfo("DecValidador",
                                    "Selecione a guia a remover.")
                return
            indice = lista.index(sel[0])
            numero = texto_de(guias[indice], "numeroGuiaPrestador") or "?"
            if not messagebox.askyesno(
                    "DecValidador",
                    f"Remover a guia {numero} do arquivo?\n\n"
                    "As demais guias continuam e podem ser enviadas. "
                    "O hash é recalculado."):
                return
            texto_atual = texto_editor()
            padrao_guias = "|".join(TIPOS_GUIA)
            blocos = list(re.finditer(
                r"<(?:\w+:)?(?:" + padrao_guias + r")(?:\s[^>]*)?>.*?"
                r"</(?:\w+:)?(?:" + padrao_guias + r")>",
                texto_atual, flags=re.DOTALL))
            if indice >= len(blocos):
                messagebox.showerror("DecValidador",
                                     "Guia não encontrada no editor.")
                return
            m = blocos[indice]
            novo = texto_atual[:m.start()] + texto_atual[m.end():]
            # quantidadeGuias do lote acompanha a remoção
            restantes = len(blocos) - 1
            novo = re.sub(r"(<(?:\w+:)?quantidadeGuias(?:\s[^>]*)?>)[^<]*"
                          r"(</(?:\w+:)?quantidadeGuias>)",
                          lambda mm: mm.group(1) + str(restantes) + mm.group(2),
                          novo, count=1)
            novo, h = _recalcular_hash_texto(novo)
            definir_texto(novo)
            estado["alterado"] = True
            janela_guias.destroy()
            analisar_e_mostrar(
                f"Guia {numero} removida; restam {restantes} guia(s). "
                f"Hash recalculado: {h} (ainda não salvo)")
        botao(quadro_botoes_guias, "🗑 Remover guia",
              remover_guia, VERMELHO, "#ffffff", True,
              largura_fixa=170, altura_fixa=34).pack(side="left", padx=(0, 8))
        def gerar_pdf():
            caminho = filedialog.asksaveasfilename(
                title="Gerar PDF das guias",
                defaultextension=".pdf",
                filetypes=[("PDF", "*.pdf")])
            if not caminho:
                return
            try:
                n = gerar_pdf_guias(texto_editor(), caminho)
            except Exception as e:
                messagebox.showerror("DecValidador",
                                     f"Não consegui gerar o PDF: {e}")
                return
            messagebox.showinfo(
                "DecValidador",
                f"PDF gerado com {n} página(s):\n{caminho}")
        botao(quadro_botoes_guias, "🖨 PDF das guias",
              gerar_pdf, AZUL, "#ffffff", True,
              largura_fixa=170, altura_fixa=34).pack(side="left", padx=(0, 8))
        def imprimir_selecionada():
            sel = lista.selection()
            if not sel:
                messagebox.showinfo("DecValidador",
                                    "Selecione a guia a imprimir.")
                return
            indice = lista.index(sel[0])
            numero = texto_de(guias[indice], "numeroGuiaPrestador") or indice + 1
            import os, tempfile
            caminho = os.path.join(
                tempfile.gettempdir(), f"guia-{numero}.pdf")
            try:
                gerar_pdf_guias(texto_editor(), caminho, indice=indice)
                os.startfile(caminho)  # preview no leitor de PDF
            except Exception as e:
                messagebox.showerror(
                    "DecValidador",
                    f"Não consegui abrir o preview: {e}\nPDF em {caminho}")
                return
            status.configure(
                text=f"Preview da guia {numero} aberto — no leitor de "
                     "PDF, clique em Imprimir e escolha a impressora.")
        botao(quadro_botoes_guias, "🖨 Imprimir guia",
              imprimir_selecionada, VERDE, "#ffffff", True,
              largura_fixa=170, altura_fixa=34).pack(side="left", padx=(0, 8))
        def imprimir_lista():
            import os, tempfile
            caminho = os.path.join(tempfile.gettempdir(),
                                   "lista-de-guias.pdf")
            try:
                gerar_pdf_lista_guias(texto_editor(), caminho,
                                      estado.get("nome") or "")
                os.startfile(caminho)
            except Exception as e:
                messagebox.showerror(
                    "DecValidador",
                    f"Não consegui abrir o preview da lista: {e}")
                return
            status.configure(
                text="Preview da lista de guias aberto — no leitor de "
                     "PDF, clique em Imprimir e escolha a impressora.")
        botao(quadro_botoes_guias, "🖨 Lista de guias",
              imprimir_lista, AZUL, "#ffffff", True,
              largura_fixa=170, altura_fixa=34).pack(side="left")
        tk.Label(janela_guias,
                 text=f"{len(guias)} guia(s) · total {fmt_brl(total)}",
                 font=("Segoe UI", 11, "bold"), fg=AZUL, bg=FUNDO,
                 anchor="w").grid(row=3, column=0, sticky="ew",
                                  padx=12, pady=(4, 12))

    for rotulo, comando, cor_fundo, cor_texto, negrito in [
        ("↻ Recalcular erros", lambda: analisar_e_mostrar(), LARANJA, "#ffffff", True),
        ("# Recalcular hash", recalcular, CARTAO, AZUL, False),
        ("⇄ Converter para a versão", converter, AZUL, "#ffffff", False),
        ("✔ Corrigir selecionado", corrigir_selecionado, LARANJA, "#ffffff", True),
        ("☰ Lista de guias", abrir_lista_guias, AZUL, "#ffffff", False),
        ("💾 Salvar", salvar_mesmo, VERDE, "#ffffff", True),
        ("💾 Salvar como…", salvar, CARTAO, AZUL, False),
    ]:
        botao(botoes, rotulo, comando, cor_fundo, cor_texto, negrito).pack(
            side="left", padx=(0, 8))
    versao.bind("<<ComboboxSelected>>", lambda _e: analisar_e_mostrar())

    def ao_editar(_evento=None):
        if editor.edit_modified():
            estado["alterado"] = True
            sincronizar_numeros()
            editor.edit_modified(False)
            status.configure(text="Texto editado — clique em 'Recalcular erros' "
                                  "para reanalisar, atualizar a lista e o selo.")
    editor.bind("<<Modified>>", ao_editar)
    editor.bind("<KeyRelease>", lambda _e: sincronizar_numeros())

    # ---- Conta e inscrição (tela que cobre o validador) -----------------
    # O cabeçalho (DecMed, Suporte, Verificar atualizações) continua
    # visível; a área do validador só abre com inscrição válida.
    tela_conta = tk.Frame(app, bg=FUNDO)
    tela_conta.grid(row=1, column=0, rowspan=6, sticky="nsew")
    tela_conta.columnconfigure(0, weight=1)
    tela_conta.rowconfigure(0, weight=1)
    cartao_conta = cartao(tela_conta)
    cartao_conta.grid(row=0, column=0, pady=24)
    cartao_conta.configure(width=540, height=660)
    cartao_conta.grid_propagate(False)
    cartao_conta.columnconfigure(0, weight=1)
    conteudo_conta = tk.Frame(cartao_conta, bg=CARTAO, padx=28, pady=22)
    conteudo_conta.grid(row=0, column=0, sticky="nsew")
    conteudo_conta.columnconfigure(0, weight=1)

    def limpar_conta():
        for filho in conteudo_conta.winfo_children():
            filho.destroy()

    def titulo_conta(texto, subtitulo=""):
        tk.Label(conteudo_conta, text=texto,
                 font=("Segoe UI", 16, "bold"), fg=AZUL,
                 bg=CARTAO, anchor="w").grid(row=0, column=0, sticky="ew")
        linha = 1
        if subtitulo:
            tk.Label(conteudo_conta, text=subtitulo,
                     font=("Segoe UI", 10), fg=ROTULO, bg=CARTAO,
                     anchor="w", justify="left", wraplength=470).grid(
                         row=linha, column=0, sticky="ew", pady=(4, 8))
            linha += 1
        return linha

    def campo_conta(linha, rotulo, mostrar=None):
        tk.Label(conteudo_conta, text=rotulo, font=("Segoe UI", 9, "bold"),
                 fg=ROTULO, bg=CARTAO, anchor="w").grid(
                     row=linha, column=0, sticky="ew", pady=(8, 2))
        entrada = tk.Entry(conteudo_conta, font=("Segoe UI", 11),
                           show=mostrar or "", relief="solid", bd=1,
                           highlightthickness=1,
                           highlightbackground=BORDA,
                           highlightcolor=AZUL)
        entrada.grid(row=linha + 1, column=0, sticky="ew", ipady=5)
        return entrada

    def aviso_conta(linha):
        rotulo = tk.Label(conteudo_conta, text="", font=("Segoe UI", 10),
                          fg=VERMELHO, bg=CARTAO, anchor="w",
                          justify="left", wraplength=470)
        rotulo.grid(row=linha, column=0, sticky="ew", pady=(10, 0))
        return rotulo

    def botoes_conta(linha, itens):
        quadro = tk.Frame(conteudo_conta, bg=CARTAO)
        quadro.grid(row=linha, column=0, sticky="ew", pady=(14, 0))
        criados = []
        for texto, comando, principal in itens:
            b = botao(quadro, texto, comando,
                      cor_fundo=AZUL if principal else CARTAO,
                      cor_texto="#ffffff" if principal else AZUL,
                      negrito=principal, largura_fixa=150, altura_fixa=36)
            b.pack(side="left", padx=(0, 8))
            criados.append(b)
        return criados

    def em_segundo_plano(trabalho, ao_terminar):
        def executar():
            try:
                resultado, erro = trabalho(), None
            except ErroConta as e:
                resultado, erro = None, e
            except Exception:
                resultado, erro = None, ErroConta(
                    "Não consegui concluir agora. Tente de novo em "
                    "instantes.")
            app.after(0, lambda: ao_terminar(resultado, erro))
        import threading
        threading.Thread(target=executar, daemon=True).start()

    def eh_administrador(sessao):
        return bool(sessao) and (sessao.get("email") or "").lower() in EMAILS_ADMINISTRADORES

    def mostrar_cabecalho_conta():
        sessao = conta["sessao"]
        acesso = conta["acesso"] or {}
        if sessao:
            botao_sair.pack(side="right", padx=(0, 6))
        else:
            botao_sair.pack_forget()
        if eh_administrador(sessao):
            botao_inscricoes.pack(side="right", padx=(0, 6))
            rotulo_validade.configure(text="Administrador")
        elif acesso.get("pode_usar") and acesso.get("valido_ate"):
            botao_inscricoes.pack_forget()
            rotulo_validade.configure(
                text=f"Válido até {formatar_data_br(acesso['valido_ate'])}")
        else:
            botao_inscricoes.pack_forget()
            rotulo_validade.configure(text="")

    def liberar_validador(aviso=""):
        conta["liberado"] = True
        botao_abrir.pack(side="left")
        mostrar_cabecalho_conta()
        tela_conta.grid_remove()
        if aviso:
            status.configure(text=aviso)
        pendente = conta.get("arquivo_pendente")
        conta["arquivo_pendente"] = None
        if pendente:
            abrir(pendente)

    def registrar_conferencia(sessao, acesso):
        from datetime import datetime, timezone
        conferencia = None
        if acesso.get("pode_usar") and acesso.get("valido_ate"):
            conferencia = {
                "email": sessao.get("email") or "",
                "valido_ate": acesso["valido_ate"],
                "conferido_em": datetime.now(timezone.utc).isoformat()}
        sessao_salvar(sessao, conferencia)

    def conferir_acesso(sessao):
        """Depois do login: confere a inscrição e mostra a tela certa."""
        conta["sessao"] = sessao
        mostrar_espera("Conferindo sua inscrição…")

        def trabalho():
            if eh_administrador(sessao):
                return {"status": "aprovado", "valido_ate": None,
                        "pode_usar": True}
            return conta_verificar_acesso(sessao)

        def terminar(acesso, erro):
            if erro is not None:
                if isinstance(erro, SemInternet):
                    salva = sessao_carregar()
                    conferencia = salva.get("ultima_conferencia")
                    if conferencia and conferencia.get("email") == \
                            sessao.get("email") and \
                            tolerancia_sem_internet(conferencia):
                        conta["acesso"] = {
                            "status": "aprovado",
                            "valido_ate": conferencia.get("valido_ate"),
                            "pode_usar": True}
                        liberar_validador(
                            "Sem internet: usando a última conferência "
                            "válida (tolerância de 3 dias). Conecte para "
                            "renovar a conferência.")
                        return
                    mostrar_estado_conta(
                        "sem_internet",
                        "Sem conexão com a internet",
                        "Não consegui conferir sua inscrição agora e a "
                        "tolerância de 3 dias sem internet já passou (ou "
                        "ainda não há conferência válida neste "
                        "computador). Conecte à internet e clique em "
                        "\"Verificar de novo\".")
                    return
                mostrar_entrada(str(erro))
                return
            conta["acesso"] = acesso
            registrar_conferencia(sessao, acesso)
            if acesso.get("pode_usar"):
                liberar_validador()
            else:
                mostrar_estado_conta(acesso.get("status") or
                                     "sem_inscricao")

        em_segundo_plano(trabalho, terminar)

    def mostrar_espera(texto):
        limpar_conta()
        linha = titulo_conta("DecValidador", texto)
        aviso_conta(linha).configure(text="Aguarde um instante…",
                                     fg=ROTULO)
        tela_conta.grid()
        tela_conta.lift()

    def mostrar_entrada(mensagem="", email_inicial=""):
        limpar_conta()
        linha = titulo_conta(
            "Entrar no DecValidador",
            "Entre com seu e-mail e senha. Se ainda não tem conta, "
            "crie a sua: você confirma o e-mail com um código de "
            "6 dígitos e a inscrição é validada pelo administrador.")
        campo_email = campo_conta(linha, "E-mail")
        campo_email.insert(0, email_inicial)
        campo_senha = campo_conta(linha + 2, "Senha", mostrar="•")
        aviso = aviso_conta(linha + 4)
        if mensagem:
            aviso.configure(text=mensagem)
        botoes = []

        def entrar():
            email = campo_email.get().strip().lower()
            senha = campo_senha.get()
            if not email or not senha:
                aviso.configure(text="Preencha e-mail e senha.")
                return
            for b in botoes:
                b.definir_habilitado(False)
            aviso.configure(text="Entrando…", fg=ROTULO)

            def terminar(sessao, erro):
                if erro is not None:
                    if erro.codigo == "email_not_confirmed":
                        mostrar_codigo(email, "signup",
                                       "Este e-mail ainda não foi "
                                       "confirmado. Digite o código de "
                                       "6 dígitos que enviamos para ele "
                                       "ou peça um novo.")
                        return
                    mostrar_entrada(str(erro), email)
                    return
                conferir_acesso(sessao)

            em_segundo_plano(lambda: conta_entrar(email, senha), terminar)

        botoes = botoes_conta(linha + 5, [
            ("Entrar", entrar, True),
            ("Criar conta", lambda: mostrar_criar_conta(
                campo_email.get().strip()), False),
            ("Esqueci a senha", lambda: mostrar_recuperar(
                campo_email.get().strip()), False)])
        campo_senha.bind("<Return>", lambda _e: entrar())
        campo_email.focus_set()
        tela_conta.grid()
        tela_conta.lift()

    def mostrar_criar_conta(email_inicial="", mensagem=""):
        limpar_conta()
        linha = titulo_conta(
            "Criar conta",
            "Depois de criar, você recebe um código de 6 dígitos no "
            "e-mail para confirmar. A inscrição fica aguardando a "
            "validação do administrador e, aprovada, vale por 1 mês.")
        campo_nome = campo_conta(linha, "Seu nome")
        campo_email = campo_conta(linha + 2, "E-mail")
        campo_email.insert(0, email_inicial)
        campo_empresa = campo_conta(linha + 4, "Empresa / clínica")
        campo_celular = campo_conta(linha + 6, "Celular (com DDD)")
        campo_senha = campo_conta(linha + 8, "Senha (mínimo 6 caracteres)",
                                  mostrar="•")
        whatsapp = tk.BooleanVar(value=False)
        tk.Checkbutton(
            conteudo_conta, variable=whatsapp,
            text="Autorizo contato pelo WhatsApp neste celular para "
                 "assuntos do DecValidador (suporte, validade e "
                 "novidades). Posso revogar depois.",
            font=("Segoe UI", 9), fg=ROTULO, bg=CARTAO, anchor="w",
            justify="left", wraplength=440,
            activebackground=CARTAO).grid(
                row=linha + 10, column=0, sticky="ew", pady=(10, 0))
        aviso = aviso_conta(linha + 11)
        if mensagem:
            aviso.configure(text=mensagem)
        botoes = []

        def criar():
            nome = campo_nome.get().strip()
            email = campo_email.get().strip().lower()
            empresa = campo_empresa.get().strip()
            celular = campo_celular.get().strip()
            senha = campo_senha.get()
            if not nome or not email or not empresa or len(senha) < 6:
                aviso.configure(
                    text="Preencha nome, e-mail, empresa e uma senha "
                         "com pelo menos 6 caracteres.")
                return
            if not celular_valido(celular):
                aviso.configure(
                    text="Confira o celular: informe DDD e número, "
                         "por exemplo (67) 99999-9999.")
                return
            for b in botoes:
                b.definir_habilitado(False)
            aviso.configure(text="Criando sua conta…", fg=ROTULO)

            def terminar(sessao, erro):
                if erro is not None:
                    mostrar_criar_conta(email, str(erro))
                    return
                if sessao:
                    conferir_acesso(sessao)
                else:
                    mostrar_codigo(
                        email, "signup",
                        "Conta criada. Digite o código de 6 dígitos "
                        "que enviamos para o seu e-mail.")

            em_segundo_plano(lambda: conta_criar(
                                 nome, email, senha, empresa, celular,
                                 whatsapp.get()),
                             terminar)

        botoes = botoes_conta(linha + 12, [
            ("Criar conta", criar, True),
            ("Já tenho conta", lambda: mostrar_entrada(
                "", campo_email.get().strip()), False)])
        campo_nome.focus_set()
        tela_conta.grid()
        tela_conta.lift()

    def mostrar_codigo(email, tipo, mensagem=""):
        limpar_conta()
        recuperacao = tipo == "recovery"
        linha = titulo_conta(
            "Digite o código do e-mail",
            f"Enviamos um código de 6 dígitos para {email}. "
            "Confira também a caixa de spam.")
        campo_codigo = campo_conta(linha, "Código de 6 dígitos")
        campo_nova_senha = None
        proxima = linha + 2
        if recuperacao:
            campo_nova_senha = campo_conta(
                proxima, "Nova senha (mínimo 6 caracteres)", mostrar="•")
            proxima += 2
        aviso = aviso_conta(proxima)
        if mensagem:
            aviso.configure(text=mensagem, fg=ROTULO)
        botoes = []

        def confirmar():
            codigo = re.sub(r"\D", "", campo_codigo.get())
            if len(codigo) != 6:
                aviso.configure(text="O código tem 6 dígitos.",
                                fg=VERMELHO)
                return
            nova_senha = (campo_nova_senha.get()
                          if campo_nova_senha else "")
            if recuperacao and len(nova_senha) < 6:
                aviso.configure(
                    text="A nova senha precisa de pelo menos "
                         "6 caracteres.", fg=VERMELHO)
                return
            for b in botoes:
                b.definir_habilitado(False)
            aviso.configure(text="Confirmando…", fg=ROTULO)

            def trabalho():
                sessao = conta_confirmar_codigo(email, codigo, tipo)
                if recuperacao:
                    conta_trocar_senha(sessao, nova_senha)
                return sessao

            def terminar(sessao, erro):
                if erro is not None:
                    mostrar_codigo(email, tipo, str(erro))
                    return
                conferir_acesso(sessao)

            em_segundo_plano(trabalho, terminar)

        def reenviar():
            aviso.configure(text="Reenviando o código…", fg=ROTULO)

            def trabalho():
                if recuperacao:
                    conta_pedir_recuperacao(email)
                else:
                    conta_reenviar_codigo(email)
                return True

            def terminar(_ok, erro):
                aviso.configure(
                    text=(str(erro) if erro else
                          "Código reenviado. Confira seu e-mail."),
                    fg=VERMELHO if erro else VERDE)

            em_segundo_plano(trabalho, terminar)

        botoes = botoes_conta(proxima + 1, [
            ("Confirmar", confirmar, True),
            ("Reenviar código", reenviar, False),
            ("Voltar", lambda: mostrar_entrada("", email), False)])
        campo_codigo.bind("<Return>", lambda _e: confirmar())
        campo_codigo.focus_set()
        tela_conta.grid()
        tela_conta.lift()

    def mostrar_recuperar(email_inicial="", mensagem=""):
        limpar_conta()
        linha = titulo_conta(
            "Esqueci a senha",
            "Informe seu e-mail: enviamos um código de 6 dígitos "
            "para você criar uma senha nova aqui no programa.")
        campo_email = campo_conta(linha, "E-mail")
        campo_email.insert(0, email_inicial)
        aviso = aviso_conta(linha + 2)
        if mensagem:
            aviso.configure(text=mensagem)
        botoes = []

        def pedir():
            email = campo_email.get().strip().lower()
            if not email:
                aviso.configure(text="Preencha o e-mail.")
                return
            for b in botoes:
                b.definir_habilitado(False)
            aviso.configure(text="Enviando o código…", fg=ROTULO)

            def terminar(_ok, erro):
                if erro is not None:
                    mostrar_recuperar(email, str(erro))
                    return
                mostrar_codigo(email, "recovery",
                               "Digite o código que enviamos e a "
                               "nova senha.")

            em_segundo_plano(
                lambda: conta_pedir_recuperacao(email) or True, terminar)

        botoes = botoes_conta(linha + 3, [
            ("Enviar código", pedir, True),
            ("Voltar", lambda: mostrar_entrada(
                "", campo_email.get().strip()), False)])
        campo_email.focus_set()
        tela_conta.grid()
        tela_conta.lift()

    def mostrar_estado_conta(estado_inscricao, titulo=None, texto=None):
        acesso = conta["acesso"] or {}
        textos = {
            "aguardando": (
                "Inscrição aguardando validação",
                "Sua conta foi confirmada e está aguardando a "
                "validação do administrador. Quando ele aprovar, "
                "sua inscrição vale por 1 mês. Clique em "
                "\"Verificar de novo\" para conferir."),
            "recusado": (
                "Inscrição não aprovada",
                "Sua inscrição não foi aprovada desta vez. Você pode "
                "pedir uma nova inscrição ou falar com o suporte."),
            "bloqueado": (
                "Conta bloqueada",
                "Esta conta está bloqueada e não pode usar o "
                "programa. Fale com o suporte pelo botão no "
                "cabeçalho."),
            "vencido": (
                "Inscrição vencida",
                "Sua inscrição venceu"
                + (f" em {formatar_data_br(acesso.get('valido_ate'))}"
                   if acesso.get("valido_ate") else "")
                + ". Peça uma nova inscrição: ela volta para a "
                  "validação do administrador e, aprovada, vale "
                  "por mais 1 mês."),
            "sem_inscricao": (
                "Inscrição não encontrada",
                "Não encontrei sua inscrição. Confirme o e-mail com "
                "o código de 6 dígitos ou fale com o suporte."),
        }
        titulo_padrao, texto_padrao = textos.get(
            estado_inscricao, textos["sem_inscricao"])
        limpar_conta()
        linha = titulo_conta(titulo or titulo_padrao, texto or texto_padrao)
        aviso = aviso_conta(linha)
        botoes = []

        def verificar_de_novo():
            if conta["sessao"]:
                conferir_acesso(conta["sessao"])
            else:
                mostrar_entrada()

        def pedir_nova():
            for b in botoes:
                b.definir_habilitado(False)
            aviso.configure(text="Pedindo nova inscrição…", fg=ROTULO)

            def terminar(_ok, erro):
                if erro is not None:
                    aviso.configure(text=str(erro), fg=VERMELHO)
                    for b in botoes:
                        b.definir_habilitado(True)
                    return
                conta["acesso"] = {"status": "aguardando",
                                   "valido_ate": None,
                                   "pode_usar": False}
                mostrar_estado_conta("aguardando")

            em_segundo_plano(
                lambda: conta_pedir_renovacao(conta["sessao"]), terminar)

        itens = [("Verificar de novo", verificar_de_novo, True)]
        if estado_inscricao in ("vencido", "recusado"):
            itens.append(("Pedir nova inscrição", pedir_nova, False))
        itens.append(("Sair", lambda: sair_conta(), False))
        botoes = botoes_conta(linha + 1, itens)
        mostrar_cabecalho_conta()
        tela_conta.grid()
        tela_conta.lift()

    def sair_conta():
        sessao = conta["sessao"]
        conta["sessao"] = None
        conta["acesso"] = None
        conta["liberado"] = False
        botao_abrir.pack_forget()
        sessao_apagar()
        mostrar_cabecalho_conta()
        mostrar_entrada("Você saiu da conta.")
        if sessao:
            em_segundo_plano(lambda: conta_sair(sessao) or True,
                             lambda _r, _e: None)

    def abrir_painel_inscricoes():
        sessao = conta["sessao"]
        if not eh_administrador(sessao):
            return
        janela_admin = tk.Toplevel(app)
        janela_admin.title(f"DecValidador {VERSAO_PROGRAMA} — Inscrições")
        janela_admin.configure(bg=FUNDO)
        janela_admin.geometry("1040x560")
        janela_admin.minsize(760, 460)
        janela_admin.columnconfigure(0, weight=1)
        janela_admin.rowconfigure(1, weight=1)
        tk.Label(janela_admin, text="Inscrições do DecValidador",
                 font=("Segoe UI", 14, "bold"), fg=AZUL,
                 bg=FUNDO, anchor="w").grid(row=0, column=0,
                                            sticky="ew", padx=12,
                                            pady=(10, 4))
        quadro = cartao(janela_admin)
        quadro.grid(row=1, column=0, sticky="nsew", padx=12, pady=6)
        quadro.columnconfigure(0, weight=1)
        quadro.rowconfigure(0, weight=1)
        colunas = ("nome", "email", "empresa", "celular", "whatsapp",
                   "status", "solicitado", "valido")
        lista = ttk.Treeview(quadro, columns=colunas, show="headings",
                             selectmode="browse")
        for coluna, rotulo, largura in [
                ("nome", "Nome", 150), ("email", "E-mail", 200),
                ("empresa", "Empresa", 150), ("celular", "Celular", 120),
                ("whatsapp", "WhatsApp", 130),
                ("status", "Situação", 110),
                ("solicitado", "Pedido em", 110),
                ("valido", "Válido até", 110)]:
            lista.heading(coluna, text=rotulo)
            lista.column(coluna, width=largura, anchor="w")
        lista.grid(row=0, column=0, sticky="nsew")
        rolagem = tk.Scrollbar(quadro, orient="vertical",
                               command=lista.yview)
        rolagem.grid(row=0, column=1, sticky="ns")
        lista.configure(yscrollcommand=rolagem.set)
        rotulo_admin = tk.Label(janela_admin, text="Carregando…",
                                font=("Segoe UI", 10), fg=ROTULO,
                                bg=FUNDO, anchor="w", wraplength=820)
        rotulo_admin.grid(row=2, column=0, sticky="ew", padx=12)
        quadro_botoes = tk.Frame(janela_admin, bg=FUNDO)
        quadro_botoes.grid(row=3, column=0, sticky="ew", padx=12,
                           pady=(6, 12))
        inscricoes = {"lista": []}
        situacoes = {"aguardando": "Aguardando", "aprovado": "Ativo",
                     "vencido": "Vencido", "recusado": "Recusado",
                     "bloqueado": "Bloqueado"}

        def recarregar():
            rotulo_admin.configure(text="Carregando inscrições…")

            def terminar(dados, erro):
                if erro is not None:
                    rotulo_admin.configure(text=str(erro), fg=VERMELHO)
                    return
                inscricoes["lista"] = dados
                lista.delete(*lista.get_children())
                ordem = {"aguardando": 0, "aprovado": 1, "vencido": 2,
                         "recusado": 3, "bloqueado": 4}
                for item in sorted(
                        dados,
                        key=lambda i: ordem.get(i.get("status"), 9)):
                    lista.insert("", "end", iid=item["id"], values=(
                        item.get("nome") or "", item.get("email") or "",
                        item.get("empresa") or "",
                        item.get("celular") or "",
                        ("Autorizado em " + formatar_data_br(
                            item.get("whatsapp_autorizado_em"))
                         if item.get("whatsapp_autorizado")
                         else "Não autorizado"),
                        situacoes.get(item.get("status"),
                                      item.get("status") or ""),
                        formatar_data_br(item.get("solicitado_em")),
                        formatar_data_br(item.get("valido_ate"))))
                aguardando = sum(1 for i in dados
                                 if i.get("status") == "aguardando")
                rotulo_admin.configure(
                    text=f"{len(dados)} inscrição(ões) · "
                         f"{aguardando} aguardando validação. "
                         "Selecione uma linha e use os botões.",
                    fg=ROTULO)

            em_segundo_plano(lambda: admin_listar_inscricoes(sessao),
                             terminar)

        def agir(acao):
            selecionado = lista.selection()
            if not selecionado:
                rotulo_admin.configure(
                    text="Selecione primeiro uma inscrição da lista.",
                    fg=VERMELHO)
                return
            usuario_id = selecionado[0]
            rotulo_admin.configure(text="Aplicando…", fg=ROTULO)

            def terminar(_ok, erro):
                if erro is not None:
                    rotulo_admin.configure(text=str(erro), fg=VERMELHO)
                    return
                recarregar()

            em_segundo_plano(
                lambda: admin_acao_inscricao(sessao, acao, usuario_id),
                terminar)

        for texto, comando, principal in [
                ("Aprovar (1 mês)", lambda: agir("aprovar"), True),
                ("Recusar", lambda: agir("recusar"), False),
                ("Bloquear", lambda: agir("bloquear"), False),
                ("Prorrogar 30 dias", lambda: agir("prorrogar"), False),
                ("Atualizar lista", recarregar, False)]:
            botao(quadro_botoes, texto, comando,
                  cor_fundo=AZUL if principal else CARTAO,
                  cor_texto="#ffffff" if principal else AZUL,
                  negrito=principal, largura_fixa=150,
                  altura_fixa=36).pack(side="left", padx=(0, 8))
        recarregar()

    def restaurar_sessao():
        salva = sessao_carregar()
        refresh = salva.get("refresh_token") or ""
        if not refresh:
            mostrar_entrada()
            return
        mostrar_espera("Entrando na sua conta…")

        def terminar(sessao, erro):
            if erro is not None:
                if isinstance(erro, SemInternet):
                    conferencia = salva.get("ultima_conferencia")
                    if conferencia and tolerancia_sem_internet(
                            conferencia):
                        conta["sessao"] = {
                            "access_token": "", "refresh_token": refresh,
                            "email": salva.get("email") or "", "nome": ""}
                        conta["acesso"] = {
                            "status": "aprovado",
                            "valido_ate": conferencia.get("valido_ate"),
                            "pode_usar": True}
                        liberar_validador(
                            "Sem internet: usando a última conferência "
                            "válida (tolerância de 3 dias). Conecte para "
                            "renovar a conferência.")
                        return
                    mostrar_entrada(
                        "Sem conexão com a internet. Conecte e entre "
                        "de novo.", salva.get("email") or "")
                    return
                sessao_apagar()
                mostrar_entrada("Sua sessão venceu. Entre de novo com "
                                "e-mail e senha.",
                                salva.get("email") or "")
                return
            conferir_acesso(sessao)

        em_segundo_plano(lambda: conta_renovar_sessao(refresh), terminar)

    atualizar_selo()
    restaurar_sessao()
    app.mainloop()



if __name__ == "__main__":
    if len(sys.argv) >= 3 and sys.argv[1] == "--analisar":
        texto, nome = ler_arquivo(sys.argv[2])
        destino = sys.argv[3] if len(sys.argv) > 3 else "4.03.00"
        # Normaliza só em memória para a análise; o arquivo não é alterado.
        _texto_normalizado, resumo, problemas = analisar_com_normalizacao(
            texto, destino, nome)
        print("Resumo:", resumo)
        for pr in problemas:
            print(f"[{pr['nivel'].upper()}] linha={pr.get('linha')} {pr['mensagem']}  ação={pr['acao']}")
        sys.exit(1 if any(pr["nivel"] == "erro" for pr in problemas) else 0)
    janela(sys.argv[1] if len(sys.argv) > 1 else None)
