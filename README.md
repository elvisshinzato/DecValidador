# DecValidador

Editor e validador de arquivos **TISS (XML)** para Windows, feito para quem
trabalha com faturamento de clínicas e prestadores e precisa entender — e
corrigir — os erros de um lote antes de enviar para a operadora.

**Desenvolvido por DecMed.** Suporte: elvisshinzato@gmail.com

## Como baixar

Na página de versões: https://github.com/elvisshinzato/DecValidador/releases

Baixe o arquivo `decvalidador-<versão>-windows.zip` da versão mais recente,
extraia numa pasta e abra o `DecValidador.bat` (precisa do Python instalado,
marcando "Add python.exe to PATH") — ou gere o executável com o
`Gerar DecValidador.exe.bat`.

Dentro do programa, o botão **"Verificar atualizações"** no cabeçalho avisa
quando sair uma versão nova e baixa para você.

## Conta e inscrição (1.3.0)

Ao abrir, o programa pede **e-mail e senha**. Quem ainda não tem conta clica
em **"Criar conta"**, confirma o e-mail com o **código de 6 dígitos** enviado
para a caixa de entrada e aguarda a **validação do administrador**. Aprovada,
a inscrição vale por **1 mês** (até o mesmo dia do mês seguinte); o cabeçalho
mostra "Válido até DD/MM/AAAA". Vencida, a pessoa pede uma **nova inscrição**
na mesma conta e volta para a validação. Sem internet, o programa aceita a
última conferência válida por até **3 dias**. Os administradores (elvisshinzato@gmail.com e shiynzato@gmail.com) veem o botão
**"Inscrições"** para aprovar, recusar, bloquear ou prorrogar.

## O que ele faz

- Valida o arquivo **primeiro na versão que ele apresenta** (3.03.01 a
  4.03.00), usando os esquemas oficiais (XSD) da ANS embutidos no programa:
  campo fora do lugar, bloco incompleto, código fora da tabela de domínio,
  soma divergente, hash — cada erro com linha, guia e explicação em
  linguagem simples (obrigatório ou opcional, por que deu erro e o que cada
  conserto faz).
- **Conserto guiado**: inserir linha faltante no lugar certo, mover campo
  fora de sequência, trocar a tag errada pela correta mantendo o valor.
  Linha obrigatória nunca é oferecida para exclusão.
- **Tabela de domínio pesquisável** ao lado do erro (CBOS, regime,
  tipoAtendimento, conselho etc.): pesquise "pediatra", clique no valor e
  o campo é preenchido. Botões "Preencher" e "Preencher para todos (N)".
- **Conversão de versão** separada da validação: converte e revalida na
  versão de destino.
- Correções que são certeza são automáticas e só informadas, sem pedir
  clique: zero à esquerda de código de tabela (conselho 6 vira 06),
  `sequencialItem` faltante ou repetido (começa no 1, sem repetir) e o
  nome do elemento da versão (`Padrao`).
- Tela fixa: clicar num erro não faz a tela pular; só o painel da direita
  rola por dentro. Mensagens quebram em linhas, sem cortar o texto.

## Limite importante

O DecValidador **não é a validação oficial da ANS nem da operadora**. Um
arquivo sem erros aqui ainda pode ser recusado por uma regra de negócio da
operadora que não está no esquema oficial, e o hash recalculado também pode
ser recusado. Confira sempre o retorno da operadora.

## Suporte

E-mail: elvisshinzato@gmail.com — ou pelo botão **Suporte** no cabeçalho do
programa, que já abre o e-mail com o assunto preenchido.
