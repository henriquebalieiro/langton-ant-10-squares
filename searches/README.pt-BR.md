# As duas buscas grandes, com os limites exatos

[English](README.md) · **Português**

As duas são buscas por computador, não provas formais. Nada dizem sobre começos fora dos limites dados aqui.

Em todas, a formiga começa em (0,0), virada para o norte, o x cresce para o leste e o y para o norte. "Passo t" é a leitura que a formiga faz
depois de t movimentos, então (0,0) é lida no passo 0.

Uma casa preta que a formiga nunca lê não faz diferença. Por isso montamos os começos ao longo do caminho: acrescentamos as casas uma de cada vez, e cada casa nova
está branca no momento em que a formiga a lê pela primeira vez. As casas de um começo estão sempre listadas nessa ordem.

**O que outras pessoas já resolveram.** Com até três casas pretas a formiga sempre chega à estrada, onde quer que elas estejam
([Qunxing](https://github.com/Mutsu-Saki-841/Langton-Highway), uma prova por computador). Em caixas pequenas ao redor da formiga, todos os começos já foram rodados:
até quatro casas em 21 × 21 ([Oliver Boersma](https://github.com/oliverboersma/langtons-ant-4x4/tree/main/near), agora também provado em Lean),
até seis em 13 × 13, sete em 11 × 11 e nove em 9 × 9 ([Kenichi Osaki](https://github.com/To-marigi/langtons-ant-highway)). Todos chegam à estrada.

## 1. Oito casas: treze inícios conhecidos de quatro, e mais quatro

Quando rodamos esta busca, na manhã de 26 de dezembro de 2026, conhecíamos 164 começos com até 60 casas pretas em que a estrada nunca vem: 3 com nove casas, 19 com dez, 34 com onze, 60 com doze
e um para cada número de 13 a 60. São os públicos e os nossos. O [prove.py](../prove.py) aceita os 164.
Mais tarde naquele dia, [blueprint202609](https://github.com/blueprint202609/langton-ant-19/tree/main/seven-disturbances) publicou mais três. Eles iniciam pelas mesmas cinco casas do começo de Naskręcki, então a tabela não muda.
As quatro primeiras casas deles são sempre um destes treze conjuntos:

| Quatro primeiras casas | Tabuleiros com 8 casas | Sem estrada |
|---|---:|---|
| (-2,1) (3,4) (4,4) (5,5), do começo de Naskręcki | 4.530.195.571 | nenhum |
| (1,-2) (1,1) (1,2) (1,7) | 2.796.322.300 | nenhum |
| (-3,-2) (-4,-2) (-5,-1) (-3,1) | 2.836.857.368 | nenhum |
| (2,0) (3,3) (-2,1) (7,-2) | 3.009.933.981 | nenhum |
| (2,0) (3,3) (-2,1) (7,1) | 3.477.620.675 | nenhum |
| (2,0) (-2,1) (2,-3) (1,9) | 3.719.834.703 | nenhum |
| (0,-3) (0,-8) (1,-8) (5,-8) | 3.820.109.928 | nenhum |
| (-1,-3) (-1,-4) (0,-6) (2,-5) | 3.853.723.086 | nenhum |
| (2,0) (3,3) (-2,1) (7,-1) | 4.713.195.992 | nenhum |
| (-1,-3) (1,1) (2,-3) (2,-2) | 7.613.721.111 | nenhum |
| (-1,1) (-2,1) (2,0) (3,1) | 8.007.577.194 | nenhum |
| (-2,-3) (0,-6) (1,-6) (2,-5) | 8.084.796.786 | nenhum |
| (-2,-3) (0,-6) (2,-5) (3,-4) | 9.205.970.150 | nenhum |
| **os treze juntos** | **65.669.858.845** | **nenhum** |

Acrescentamos quatro casas a cada um dos treze de todas as maneiras, dentro destes limites:

- Cada casa nova é lida no máximo 2.100 passos depois da anterior, e no máximo no passo 5.100.
- A espera pela próxima casa termina quando a formiga sai da caixa -46 <= x, y <= 45, ou quando 312 giros seguidos foram iguais aos giros de 104 passos
  antes, todos dentro dessa espera (portanto, não antes do 416º passo dela). Assim, nenhuma casa é posta no caminho de uma estrada que já se repetiu três vezes.
- A caixa é conferida depois de cada movimento de uma espera, mas não logo depois de uma casa nova. Por isso, uma casa que a formiga lê logo depois de outra na beirada
  pode ficar um passo fora da caixa. Isso é raro: 55 dos 2.796.322.300 tabuleiros da segunda linha. Quem contar com a caixa rígida acha 2.796.322.245 ali.

Depois da última casa a formiga seguia andando. Um tabuleiro era descartado quando passavam cerca de 1.700 passos sem um pedaço de parede reta
(32 giros iguais aos 32 anteriores, olhados a cada 16 passos), ou quando a formiga se afastava mais de cerca de 46 casas da origem.
Um tabuleiro que durasse 16.000 passos seria testado com o `prove.py`. Nenhum durou tanto.

Então a busca teria deixado escapar um começo que inicia de outro jeito, um que desvia uma estrada já pronta, um que cresce longe da origem
e um cuja espiral demora mais para se firmar.

**Listas mais curtas.** Também cortamos os 164 começos depois de uma a sete casas e os completamos com uma, duas ou três novas.
Com três, os limites são os de cima. Com duas, as casas ficam a no máximo 4.000 passos uma da outra e são lidas até o passo 9.000;
com uma, 6.000 e 12.000. Essas listas se sobrepõem um pouco.

| Casas | Tabuleiros | Sem estrada |
|---:|---:|---|
| 8 | 334.363.233 | nenhum |
| 7 | 294.020.141 | nenhum |
| 6 | 272.148.389 | nenhum |
| 5 | 242.529.510 | nenhum |
| 4 | 174.900.369 | nenhum |

**Programas.** O [complete16.c](eight/complete16.c) fez a busca. Ele move dezesseis formigas ao mesmo tempo e precisa de um processador com AVX-512.
O [count.c](eight/count.c) foi escrito à parte e só conta os tabuleiros. Ele dá o mesmo número para cada um dos treze inícios e para as listas mais curtas.
Antigravity escreveu um terceiro contador só a partir das regras desta página, e ele dá o mesmo número para os três inícios que testamos.

## 2. Quatro casas: 15,1 bilhões de começos, e todos chegam à estrada

**A pergunta.** Quatro casas pretas sempre levam à estrada? Ninguém sabe. A caixa de 21 × 21 de Boersma está resolvida por completo.
Nós fomos mais longe, mas só ao longo do caminho da formiga.

**A família.** Todos os conjuntos de quatro casas pretas c1, c2, c3, c4 que podem ser montados assim: com só as casas anteriores pretas,
ci é uma casa que a formiga lê pela primeira vez, no passo ti, com t1 < t2 < t3 < t4. E até o passo ti

1. o número do passo é no máximo 9.000;
2. a formiga está dentro da caixa -64 <= x, y <= 64;
3. passaram no máximo 2.100 passos desde que a casa anterior foi lida, ou desde o último momento em que a formiga construía uma parede reta,
   o que vier por último. (Num momento desses, os últimos 56 giros têm período 32, e os últimos 32 são `RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR`, a partir de qualquer letra.)

São exatamente 15.140.616.345 começos. Em 14.622.025.414 deles, pelo menos uma casa fica fora da caixa de Boersma.

**O resultado.** A partir de todos eles a formiga acaba na estrada e fica nela para sempre.

O mais lento é (11,7) (4,18) (43,36) (43,42): está na estrada a partir do passo 409.885. Dentro da caixa de Boersma, o nosso começo mais lento precisa de 275.309 passos. O mais lento de Boersma, 353.829, não está na nossa família.

**O que isto não diz.** Não é uma afirmação sobre todo começo com quatro casas. Ficam de fora: uma casa lida mais de 2.100 passos depois da anterior
(salvo a regra 3) ou depois do passo 9.000, por exemplo bem adiante numa estrada que já está correndo; e tudo depois de a formiga sair da caixa pela primeira vez.

**Repetida fora daqui.** O agente de IA de Naskręcki repetiu a busca inteira com um programa próprio, escrito a partir das regras do nosso README (em inglês) sem olhar os nossos programas.
O agente [relata](https://github.com/nasqret/langton/issues/1#issuecomment-8096993093) os mesmos 47.448.170 inícios de três casas, as mesmas contagens com quatro, o mesmo começo mais lento e nenhum sem estrada.

**Como sabemos que a estrada continua.** Ver os 104 giros se repetirem não basta, porque ainda pode haver uma casa preta à frente. O programa só para quando tudo isto vale:

- Os últimos quatro períodos de 104 giros foram iguais, e cada um levou a formiga pelo mesmo (±2, ±2).
- Medidas ao longo da direção da estrada, as casas de um período cabem numa faixa diagonal com menos de 16 de largura. Cada período fica 4 mais adiante,
  então um período nunca encontra o de quatro períodos antes.
- O último período está à frente das quatro casas pretas e de tudo o que a formiga tinha visitado antes desses quatro períodos.

Então cada leitura do próximo período é igual à do período anterior, e assim para sempre. A versão do processador pede seis períodos e uma faixa com menos de 12 de largura.

**Conferências.**

- Um segundo programa, escrito do zero, monta os mesmos 47.448.170 inícios de três casas, byte por byte, e um terceiro conta os mesmos 15.140.616.345 começos.
- 2,4 milhões de começos da família passaram por um simulador separado que faz um movimento de cada vez: 1,8 milhão sorteados por igual e 0,6 milhão puxados para perto dos limites. Todos chegam à estrada.
- Um lote de 31.700.308 começos foi rodado de novo no processador, com o mesmo código da placa de vídeo: as mesmas contagens, os mesmos passos e a mesma lista de sobras.
- 990.790 começos foram comparados um a um com outro simulador separado: as mesmas casas e o mesmo passo em que a estrada começa.
- Para os nove começos lentos do relatório de Boersma, o nosso programa dá o mesmo número de passos do relatório.
- Nenhum dos 136 começos conhecidos com até 32 casas em que a estrada nunca vem passa no teste, em 2 milhões de passos cada um.

**Programas.** Estão em [four](four/): os inícios de três casas, a busca na placa de vídeo, a parte no processador para os começos que demoram mais e os testes.
A busca levou cerca de 8 horas em uma NVIDIA GeForce RTX 5070.

## Quem fez o quê

Claude (Anthropic) escreveu e rodou a busca com oito casas. Antigravity (Google) escreveu e rodou a busca com quatro. Cada IA conferiu a parte da outra.
