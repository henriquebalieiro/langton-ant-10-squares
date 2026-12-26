# Formiga de Langton: novos começos com nove e dez casas pretas

[English](README.md) · **Português**

Henrique Balieiro, 25 e 26 de dezembro de 2026

**[Página interativa](https://henriquebalieiro.github.io/langton-ant-10-squares/?lang=pt)** — veja a formiga andar ao vivo, olhe de perto os 19 começos e teste os seus. Em inglês e português.

**[Artigo no Hexagon: 2612.08547](https://hexagonmath.org/2612.08547)** — a prova, a cronologia e os limites das buscas, em inglês. Também [em português (PDF)](https://henriquebalieiro.github.io/langton-ant-10-squares/artigo_pt.pdf).

A formiga de Langton vira à direita na casa branca e à esquerda na preta, troca a cor da casa e anda um passo.
Saindo de um tabuleiro vazio, ela acaba construindo a "estrada", os mesmos 104 giros repetidos para sempre.
Em dezembro de 2026, Benjamin Gundersen encontrou o primeiro começo finito em que isso nunca acontece.

Esta página traz dois começos com 9 casas pretas e dezessete com 10. Em nenhum deles a formiga chega a construir a estrada.
Cada um tem uma prova conferida pelo Lean 4.

**Novo: [quatro cores](four-colours/README.pt-BR.md).** Para duas formigas de quatro cores, basta uma única casa pintada: elas desenham um quadrado que cresce para sempre. Os 89 começos estão provados no Lean.

**Nove casas.** Os nossos dois começos apareceram em 26 de dezembro de 2026, às 03:12 e às 03:17 UTC. [O primeiro começo com 9 casas](https://nasqret.github.io/langton/#9),
de Bartosz Naskręcki, tinha sido publicado às 02:27 UTC daquele dia, e os nossos nasceram dele: mantivemos as cinco primeiras casas, na ordem em que a formiga chega a elas,
e procuramos outras quatro para acrescentar.

**Dez casas.** Achamos os começos 1 a 14 por conta própria em 25 de dezembro de 2026, entre 07:41 e 07:58 UTC, o número 15 às 13:01 UTC, o número 16 às 17:36 UTC
e o número 17 por volta das 18:57 UTC. offroad-ant publicou os dois primeiros começos com 10 casas às 10:31 UTC daquele dia, enquanto ainda conferíamos os nossos quatorze primeiros,
e pode muito bem ter achado esses dois ainda antes. Os nossos dezessete são todos diferentes deles. Os dezenove começam pelas mesmas três casas,
na ordem em que a formiga chega a elas: (2,0) (3,3) (-2,1).

Os começos 1 a 16 foram publicados aqui em 25 de dezembro de 2026 às 18:44 UTC, e o começo 17 às 22:16 UTC.
Dos começos com 9 casas, o número 1 foi publicado em 26 de dezembro às 03:22 UTC e o número 2 às 03:38 UTC. (Em Brasília são três horas a menos que em UTC.)

Em todas as listas abaixo, a formiga começa em (0,0), virada para o norte. O x cresce para o leste e o y para o norte. A casa em que ela começa é branca.

## Nove casas pretas

```
 1  (-2,1) (3,4) (4,4) (5,5) (4,7) (7,11) (6,11) (5,8) (2,7)
 2  (-2,1) (3,4) (4,4) (5,5) (4,7) (5,10) (5,8) (2,7) (5,14)
```

`nine.txt` tem a mesma lista. As provas em Lean são `lean/Nine.lean` para o número 1 e `lean/Nine2.lean` para o número 2.
Conferimos também o começo de Naskręcki, com as mesmas provas em Python e em Lean, e as duas o aceitam. O arquivo em Lean é [Naskrecki9.lean](lean/Naskrecki9.lean).

Os dois fazem a mesma espiral do começo de Naskręcki: as mesmas peças de ligação, 3.504 + 512·m passos na volta m e 232 casas pretas a mais depois de cada volta.
Algumas dessas peças não aparecem em nenhum dos nossos começos com 10 casas. Cada um dos dois tem sete casas em comum com aquele começo: outras duas entram no lugar de (4,11) e (3,14).

**Como foram achados.** As cinco primeiras casas do começo de Naskręcki são (-2,1) (3,4) (4,4) (5,5) (4,7). Acrescentamos quatro casas a elas de todas as maneiras
(no máximo 2.100 passos entre uma casa e a próxima, nenhuma depois do passo 5.100): 3,0 bilhões de tabuleiros. Isso devolveu o começo de Naskręcki e os dois acima, e mais nada.
Os outros limites são os da [busca por 9](#a-busca-por-9), mais abaixo.

**E com 8 ou menos?** Quando rodamos esta busca, na manhã de 26 de dezembro, conhecíamos 164 começos com até 60 casas em que a estrada nunca vem, os públicos e os nossos, e o `prove.py` aceita todos.
Eles têm só treze inícios diferentes de quatro casas, e três começos que [blueprint202609](https://github.com/blueprint202609/langton-ant-19/tree/main/seven-disturbances) publicou mais tarde naquele dia não trazem nenhum início novo. A cada um dos treze acrescentamos quatro casas de todas as maneiras, dentro dos mesmos limites: 65,7 bilhões de tabuleiros,
4,5 bilhões deles com o início do começo de Naskręcki. Também pegamos os inícios de cinco, seis e sete casas e acrescentamos três, duas e uma: 0,3 bilhão de tabuleiros.
Os mesmos inícios, encurtados e completados até 7, 6, 5 e 4 casas, dão mais 1,0 bilhão. A busca não achou nenhum começo que evite a estrada.
**Isto não prova que não exista nenhum.** Teria escapado um começo que iniciasse de outro jeito, que pusesse uma casa no caminho de uma estrada que já se repetiu três vezes,
ou cuja espiral demorasse mais para se firmar. Os treze inícios, a contagem de cada um e os programas estão em [searches](searches/README.pt-BR.md).
(Correção de 26 de dezembro: o texto em inglês dizia antes que nenhum desses tabuleiros evita a estrada. Mas um tabuleiro era descartado quando nenhuma espiral se firmava, e não era seguido até a estrada.)

## Quatro casas pretas: 15,1 bilhões de começos, e todos chegam à estrada

Com até três casas pretas a formiga sempre chega à estrada, onde quer que elas estejam ([Qunxing](https://github.com/Mutsu-Saki-841/Langton-Highway), uma prova por computador).
Com quatro, ninguém sabe. Oliver Boersma resolveu [todos os começos com casas a no máximo 10 posições da formiga](https://github.com/oliverboersma/langtons-ant-4x4/tree/main/near),
uma caixa de 21 × 21, e isso agora também está provado em Lean. Nós fomos mais longe, mas só ao longo do caminho da formiga. Acrescentamos quatro casas, uma de cada vez, cada uma numa casa que está branca quando a formiga a lê pela primeira vez:

- no máximo 2.100 passos depois da anterior, ou depois do último momento em que a formiga construía uma parede reta, o que vier por último;
- no máximo no passo 9.000, e antes de a formiga sair pela primeira vez da caixa -64 <= x, y <= 64.

São 15.140.616.345 começos. Em 14.622.025.414 deles, pelo menos uma casa fica fora da caixa de Boersma. Seguimos cada começo até ter certeza de que a estrada continuaria para sempre.
**Nenhum evita a estrada.** O mais lento, (11,7) (4,18) (43,36) (43,42), está nela a partir do passo 409.885.

Esta é uma busca por computador, não uma prova formal, e nada diz sobre quatro casas fora desses limites.
[O agente de IA de Naskręcki repetiu a busca](https://github.com/nasqret/langton/issues/1#issuecomment-8096993093) com um programa próprio, escrito a partir das regras deste README (em inglês) sem olhar os nossos programas, e relata as mesmas contagens e o mesmo começo mais lento.
As regras exatas, as conferências e os programas estão em [searches](searches/README.pt-BR.md#2-quatro-casas-151-bilhões-de-começos-e-todos-chegam-à-estrada).

## Dez casas pretas

**O que há de novo nas espirais.** A formiga constrói paredes retas e as junta com peças de ligação. Nos começos 1 a 16, uma dessas peças
contém o mesmo trecho de 119 giros, uma vez por volta dupla (`R` é direita e `L` é esquerda):

```
RLRRRRLRLRRRRLRLLLLRRRRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRLLLLRR
RRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLL
```

O começo 17 não contém esse trecho. A espiral dele é de outro tipo, com duas peças de ligação, de 305 e de 273 giros, que os dezesseis primeiros não têm.
Os três primeiros começos com 9 casas, achados depois, contêm o trecho, também uma vez por volta dupla. Os quatro que Naskręcki publicou em 26 de dezembro, às 20:40 UTC, contêm o trecho duas vezes por volta dupla. Conferimos esses quatro por 1.000.000 de passos.

Nem o trecho nem essas duas peças aparecem nos primeiros 40.000 passos dos 730 começos da lista pública, nem nos dos treze novos de offroad-ant
(comparação feita em 25 de dezembro). Pelas peças, as dezessete espirais são de cinco tipos: começos 1, 2 e 10 a 13; começos 3 e 14; começos 4 a 7;
começos 8, 9, 15 e 16; começo 17.

**Os começos:**

```
 1  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (10,-2) (12,-1) (12,0)
 2  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (10,-2) (12,0) (11,1)
 3  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (10,-1) (9,1) (9,5)
 4  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (9,1) (12,-2) (13,1)
 5  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (9,1) (12,0) (12,1)
 6  (2,0) (3,3) (-2,1) (7,-1) (4,7) (1,9) (9,-4) (9,1) (12,-2) (13,1)
 7  (2,0) (3,3) (-2,1) (7,-1) (4,7) (1,9) (9,-4) (9,1) (12,0) (12,1)
 8  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (10,-2) (12,4) (12,5)
 9  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (10,-2) (12,2) (12,5)
10  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (9,1) (13,0) (15,1)
11  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (9,1) (12,-2) (15,1)
12  (2,0) (3,3) (-2,1) (7,-1) (4,7) (1,9) (9,-4) (9,1) (13,0) (15,1)
13  (2,0) (3,3) (-2,1) (7,-1) (4,7) (1,9) (9,-4) (9,1) (12,-2) (15,1)
14  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (10,-2) (13,4) (15,5)
15  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (10,-2) (9,5) (10,3)
16  (2,0) (3,3) (-2,1) (7,-2) (7,-1) (4,7) (1,9) (9,3) (10,3) (10,-2)
17  (2,0) (3,3) (-2,1) (7,-1) (4,7) (1,9) (8,4) (7,5) (9,-4) (9,0)
```

`starts.txt` tem a mesma lista, um começo por linha.

![Esquerda: o começo 1 depois de 60.000 passos, uma espiral quadrada. Direita: o mesmo começo sem a casa (12,0), uma estrada.](start01.png)

Esquerda: o começo 1 depois de 60.000 passos. Direita: o mesmo começo sem a casa (12,0).

## Confira por conta própria

```
python3 prove.py "2,0 3,3 -2,1 7,-2 7,-1 4,7 1,9 10,-2 12,-1 12,0"   # cerca de um segundo, sem bibliotecas
lean lean/Start01.lean                                              # Lean 4.20.0, só a biblioteca central, cerca de um minuto, 4 GB
```

Cada arquivo em Lean funciona sem os outros. Para confiar no resultado, basta ler a regra no topo e dois teoremas no final:

```lean
theorem never_periodic_turns (Q : Nat) (hQ : 0 < Q) :
    ¬ ∃ T, ∀ t, T ≤ t → turn (start [...]) (t + Q) = turn (start [...]) t
theorem no_highway :
    ¬ ∃ T, ∀ t, T ≤ t → turn (start [...]) (t + 104) = turn (start [...]) t
```

Não há `sorry` (buraco deixado numa prova) nem `native_decide` (atalho que confia no compilador). O Lean informa os axiomas `propext`, `Classical.choice` e `Quot.sound`.

## Por que é para sempre

O mais tardar a partir do passo 14.329, o percurso se divide em voltas duplas. A volta m lê a palavra

    V^(a1 + k1·m) W1 V^(a2 + k2·m) W2 ... V^(an + kn·m) Wn

em que V é um bloco de 32 giros que leva a formiga 4 casas ao longo de uma parede, e os Wi são as peças de ligação.
Nos começos 1 a 16, a volta m leva 4.104 + 512·m passos e deixa 216 casas pretas a mais do que havia. No começo 17, ela leva 4.144 + 512·m passos
e deixa 232 a mais. Nos começos com 9 casas, ela leva 3.504 + 512·m passos e deixa 232 a mais. Cada volta começa 4 casas mais para fora que a anterior.

Agora dobre o tabuleiro: puxe 4 casas para dentro tudo o que está fora de uma faixa central. As casas que cada letra visita na volta m+1
são exatamente as que, com a dobra, caem sobre as casas que ela visita na volta m. Algumas casas não combinam de cor com a dobra,
e a formiga nunca mais volta a elas. Por isso ela lê cada volta corretamente, e os giros nunca se tornam periódicos.

## O que foi conferido

Para cada começo desta página:

1. A conferência finita em Python (`prove.py`).
2. O mesmo argumento em Lean 4, escrito do zero.
3. 5 bilhões de passos só com a regra: nenhuma estrada.
4. Um milhão de passos em nove linguagens de programação: a mesma posição, a mesma direção e o mesmo número de casas pretas.
5. Um bilhão de passos para a frente e depois desfeitos: de volta exatamente ao começo.
6. Sete cópias espelhadas e giradas: o mesmo percurso.
7. Dois bilhões de giros previstos antes de acontecerem: todos certos.
8. Uma casa qualquer retirada, 188 tabuleiros ao todo: a estrada volta em todos.
9. 10 trilhões de passos com um simulador que lembra o que já viu: a posição, a direção e o número de casas pretas
   batem com a fórmula. O começo 1 foi até 1 quatrilhão de passos.

E para os próprios programas:

10. Os mesmos programas nos 730 começos da lista pública: nenhuma estrada em nenhum, e o `prove.py` aceita os 730.

Só os dois primeiros dizem algo sobre o "para sempre".

**Uma segunda opinião.** Outro agente de IA (no Google Antigravity), em outro computador, conferiu os dezessete começos com 10 casas de seis maneiras, com programas próprios
em Java, Python e JavaScript: 100 milhões de passos; o mesmo percurso com um segundo programa; 10 milhões de passos e a volta; uma casa retirada;
a volta dupla 500 prevista e depois alcançada; e uma prova própria por indução. O agente recebeu o pedido de não abrir os nossos programas nem os resultados, e relata que não abriu.
Os dezessete passaram. Recalculamos com um programa novo as posições, as contagens e os passos de início da estrada que estavam no relatório: tudo igual.
Em 26 de dezembro os dois começos com 9 casas passaram nos mesmos seis testes. Junto com eles mandamos, sem avisar, um terceiro tabuleiro que chega à estrada, e ele foi pego.

**De fora.** [A página de Naskręcki](https://nasqret.github.io/langton/) lista os nossos dezenove começos e confirma cada um com um programa próprio.
Os enunciados em Lean dos começos com 9 casas foram lidos lá, mas as provas não foram compiladas.
blueprint202609 relata ter adaptado o verificador de dobra do nosso [Naskrecki9.lean](lean/Naskrecki9.lean) para provar um começo com 11 casas e um com 10 ([seven-disturbances](https://github.com/blueprint202609/langton-ant-19/tree/main/seven-disturbances)).

## Como os começos com 10 casas foram achados

Uma casa preta só faz diferença quando a formiga pisa nela pela primeira vez, então um começo pode ser montado uma casa de cada vez.
Nos começos 1 a 15, guardamos os percursos que pareceram uma espiral por mais tempo e testamos neles todas as próximas casas possíveis.

Os começos 16 e 17 vieram de um programa mais rápido, que testa todas as maneiras de completar um início dado, dentro de limites fixos. Os começos com 10 a 12 casas
que conhecíamos até então têm só nove inícios diferentes de sete casas. Acrescentamos três casas a cada um dos nove de todas as maneiras
(no máximo 3.200 passos entre uma casa e a próxima, nenhuma depois do passo 8.000): 437 milhões de tabuleiros.
Isso devolveu os 17 começos que já conhecíamos e o começo 16, e mais nada.

Depois acrescentamos quatro casas a cada um dos seis inícios de seis casas deles (no máximo 2.100 passos entre uma casa e a próxima, nenhuma depois do passo 5.100,
e no máximo três das quatro esperas com 100 passos ou mais): 10,2 bilhões de tabuleiros. Isso deu o começo 17 e 17 dos 18 começos que já conhecíamos.
Faltou o primeiro começo de offroad-ant, em que as quatro esperas são longas. Uma última busca testou exatamente os tabuleiros que tinham ficado de fora,
com as quatro esperas longas: 15,3 bilhões de tabuleiros. Ela deu o primeiro começo de offroad-ant e mais nada. Então, dentro desses limites,
estes 19 começos com 10 casas, os nossos dezessete e os dois de offroad-ant, são os únicos com esses seis inícios.

## A busca por 9

Em 25 de dezembro testamos mais de 6 bilhões de tabuleiros com 9 casas e não achamos nenhum que evite a estrada. Poucas horas depois,
Bartosz Naskręcki publicou um. Esse começo não estava entre os nossos tabuleiros, porque inicia de um jeito diferente dos que conhecíamos.
Isto é o que tínhamos testado:

- 6,3 bilhões vêm de uma busca que é completa dentro de limites. Com o começo 17 incluído, os começos que conhecemos têm 14 inícios de oito casas,
  10 de sete, 6 de seis e 5 de cinco, e completamos cada um deles até 9 casas de todas as maneiras: uma casa até o passo 20.000; duas casas até o passo 14.000, com no máximo 8.000 passos entre elas;
  três casas até o passo 8.000, com no máximo 3.200 passos entre elas; quatro casas até o passo 5.100, com no máximo 2.100 passos entre elas e no máximo três
  das quatro esperas com 100 passos ou mais. As listas se sobrepõem, então alguns tabuleiros foram contados duas vezes; só a lista de quatro casas tem 6,0 bilhões de tabuleiros diferentes.
- Os outros 526 milhões foram montados uma casa de cada vez a partir dos tabuleiros mais promissores, então a escolha dos tabuleiros foi nossa.
  Alguns deles podem ter aparecido em mais de uma rodada.

Os limites da parte completa: tudo fica na caixa -46 <= x, y <= 45 (uma casa lida logo depois de outra na beirada pode ficar um passo fora); nenhuma casa é posta no caminho de uma estrada que já se repetiu três vezes;
e um tabuleiro é descartado quando, nos primeiros 16.000 passos depois da última casa, passam 1.700 passos sem um pedaço de parede reta.
Nos começos com 10 a 12 casas que conhecíamos até então, a maior espera desse tipo é de 1.461 passos. Uma espiral que precisasse de mais tempo para começar, ou de um tipo bem diferente,
teria escapado. Os mesmos limites valem para as duas buscas que deram os começos 16 e 17.

Notas que podem poupar o tempo de alguém:

- Todo começo com até 12 casas que tínhamos olhado até 25 de dezembro (19 com 10 casas, 30 com 11, 36 com 12) inicia por um de dois trios,
  na ordem em que a formiga chega às casas: (2,0) (3,3) (-2,1) ou (2,0) (-2,1) (2,-3). O segundo vem do começo de Peiyuan Cai.
  Os começos com 9 casas não iniciam assim, nem quatro começos com 11 que offroad-ant publicou depois, nem os três começos de blueprint202609.
- Esses dois trios são especiais. Chame um canto de regular se os giros que juntam as duas paredes dele também aparecem numa espiral provada.
  Entre os tabuleiros de sete casas montados a partir de tabuleiros de seis casas com um canto regular, cerca de 1 em 200 a 1 em 500 tinham dois seguidos
  com esses trios. Numa amostra sorteada entre todos os trios, foi 1 em 3,4 milhões.
- Nos tabuleiros promissores com sete ou oito casas, o canto entre a parede que vai para o oeste e a que vai para o sul, e o canto entre a que vai para o sul
  e a que vai para o leste, ficam regulares quase sozinhos: 98% ou mais no primeiro e 90% ou mais no segundo, nas nossas amostras.
  Os outros dois são a parte difícil. Nos começos 1 a 15 sem a última casa, o canto entre a parede que vai para o leste e a que vai para o
  norte já é regular todas as vezes, e o canto entre a que vai para o norte e a que vai para o oeste nunca é.

## Agradecimentos

O argumento da dobra é de Benjamin Gundersen, e a forma com voltas duplas é de offroad-ant. Aprendemos as duas coisas no artigo de Peiyuan Cai.
Os nossos começos com 9 casas nasceram do que Bartosz Naskręcki publicou.
A busca com quatro casas parte dos resultados de Qunxing e de Oliver Boersma, e o relatório de Boersma nos deu nove começos lentos para testar o nosso programa.
A lista de começos e a história estão na [página de Naskręcki](https://nasqret.github.io/langton/).

## Autoria e uso de IA

**Autoria:** Henrique Balieiro ("Clark"), que iniciou e conduziu o projeto: pediu que a busca seguisse abaixo de dez casas,
até onde desse, e pediu, antes de qualquer publicação, dez conferências por métodos diferentes e pelo menos mais cinco por uma segunda IA.
Também pediu o registro exato dos horários das descobertas e aprovou o que foi publicado.

**Uso de IA,** sob essa condução: Claude (Anthropic) achou os começos, escreveu os programas, as provas e este texto, e rodou a busca com oito casas.
Antigravity (Google) escreveu e rodou a busca com quatro casas, conferiu os começos com programas próprios e desenhou a página interativa.

As provas são conferidas por programas (Python e Lean).

Para citar o artigo:

> Henrique Balieiro. *Two nine-square and seventeen ten-square initial configurations for Langton's ant without a highway.* Hexagon 2612.08547, 26 de dezembro de 2026.
> https://hexagonmath.org/2612.08547

Para citar esta página:

> Henrique Balieiro. *Langton's ant: new starts with nine and ten black squares.* 26 de dezembro de 2026.
> https://github.com/henriquebalieiro/langton-ant-10-squares

## Licença

[MIT](LICENSE). As ideias e os outros começos citados acima são das pessoas citadas ali.
