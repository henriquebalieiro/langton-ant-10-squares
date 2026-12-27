# Quatro cores: uma casa pintada, e o quadrado nunca para de crescer

[English](README.md) · **Português**

Henrique Balieiro, 26 de dezembro de 2026

**[Artigo no Zenodo: 10.5281/zenodo.25671873](https://doi.org/10.5281/zenodo.25671873)** — esta página em PDF, em inglês e português, com os programas e as provas em Lean.

![Dois quadrados desenhados pela formiga. O da esquerda, da regra LRRR, é cheio. O da direita, da regra RLRR, é oco. Nos dois há linhas do centro até os cantos.](squares.png)

*À esquerda: regra LRRR depois de 60.000 passos, com uma casa pintada da cor 3 em (1,-5). À direita: regra RLRR depois de 120.000 passos, com uma casa pintada da cor 3 em (1,0).
A formiga começa em (0,0), virada para o norte. A cor 0 é preta, a 1 é roxa, a 2 é vinho e a 3 é rosa. A formiga é a casinha laranja na borda de cima.*

A formiga de Langton tem parentes com mais cores. Cada parente tem uma palavra de regra, com uma letra para cada cor. Na casa de cor 0 a formiga vira
pela primeira letra (R é direita, L é esquerda), na cor 1 pela segunda, e assim por diante. Depois a casa passa para a cor seguinte, e após a última cor volta a 0.
A formiga anda um passo. A formiga de Langton é a RL. No chão vazio, em que todas as casas têm a cor 0, ela acaba construindo uma estrada:
as mesmas viradas se repetem sem parar, e a formiga se afasta para sempre. Casa pintada é a que tem a cor 1, 2 ou 3 no começo.

Com quatro cores existem sete dessas formigas que viram para os dois lados, sem contar as imagens de espelho. Para duas delas, **LRRR** e **RLRR**, não conhecemos ninguém que saiba dizer
o que acontece no chão vazio. A tabela do [langtonsant.es](https://www.langtonsant.es/db/rules) não tem estrada para elas (lá são os números 14 e 13),
e nenhuma apareceu nas nossas contas de 100 bilhões de passos para cada uma. lcww1 acompanhou as duas por mais de 3,9 trilhões de passos, e [a pergunta continua em aberto](https://github.com/lcww1/turmite-field-atlas/tree/09baea6f83c2f6d53227904054b888265262aeba/data/short-sweep/short-powers).

**Com uma única casa pintada, dá para saber o futuro inteiro. Em 89 desses começos a formiga dá voltas em um quadrado que cresce para sempre, e por isso nunca constrói uma estrada.**
Cada um dos 89 tem uma prova por computador, e os 89 também estão provados no Lean 4. Uma casa pintada é o mínimo possível, fora o próprio chão vazio.

| regra | começos | o quadrado |
|---|---|---|
| LRRR | 4 | cheio: a formiga passa duas vezes por quase todas as casas de dentro, e elas ficam na cor 2 |
| RLRR | 85 | oco: a formiga passa quatro vezes, e quase todas as casas de dentro voltam à cor 0 |

São todos os quadrados que achamos com a casa pintada a no máximo 6 colunas e 6 linhas da formiga, em qualquer uma das três cores.

## Os começos

A formiga começa em (0,0), virada para o norte. O x cresce para o leste e o y para o norte. [squares.csv](squares.csv) tem os 89 começos. Aqui estão os quatro da LRRR,
os três da RLRR em que a nossa prova começa mais cedo e o que começa mais tarde:

| regra | cor | casa | regular a partir do passo | passos no ciclo n = 0, 1, 2, ... | caixa do ciclo n |
|---|---|---|---|---|---|
| LRRR | 3 | (1,-5) | 2.037 | 230 + 16n | 28 + 2n por 28 + 2n |
| LRRR | 3 | (-5,-1) | 3.181 | 258 + 16n | 31 + 2n por 32 + 2n |
| LRRR | 1 | (6,-5) | 7.345 | 382 + 16n | 48 + 2n por 46 + 2n |
| LRRR | 2 | (1,-2) | 8.169 | 422 + 16n | 49 + 2n por 55 + 2n |
| RLRR | 3 | (1,0) | 5.515 | 1.228 + 128n | 45 + 4n por 42 + 4n |
| RLRR | 2 | (2,1) | 5.623 | 1.260 + 128n | 46 + 4n por 43 + 4n |
| RLRR | 1 | (3,1) | 5.927 | 1.292 + 128n | 47 + 4n por 44 + 4n |
| RLRR | 1 | (-3,-5) | 135.283 | 5.108 + 128n | 163 + 4n por 168 + 4n |

Um ciclo é uma volta no quadrado na LRRR e duas voltas na RLRR. A cada volta o quadrado ganha uma linha ou coluna em cada lado.
A caixa de um ciclo é o menor retângulo que contém todas as casas em que a formiga pisa naquele ciclo, até a primeira casa do ciclo seguinte. A largura vem primeiro.
Nos 89, os dois lados diferem em no máximo 7 casas, e a diferença nunca muda. Por isso dizemos quadrado.

O passo da tabela é o primeiro a partir do qual a nossa prova em Python funciona. O caminho já é regular pelo menos dois ciclos antes.

## Confira você

```
python prove_squares.py     prova os 89 começos, em poucos segundos
python check_squares.py     roda cada começo por 2 milhões de passos e compara com squares.csv
python lean/check_lean.py   confere as 89 provas em Lean, com o Lean 4.20.0 (cerca de meia hora, dois arquivos por vez, até 6 GB de memória cada)
```

Os programas estão em inglês e precisam do Python 3.8 ou mais novo. Os dois primeiros não precisam de mais nada.

Para um começo só, entre na pasta [lean](lean) e rode, em um terminal do tipo Unix, como o bash,

```
lean -o FourColourAnt.olean FourColourAnt.lean
LEAN_PATH=. lean Start01.lean
```

Para confiar na prova em Lean, basta ler as definições listadas no alto de [FourColourAnt.lean](lean/FourColourAnt.lean)
(a regra, o começo, a posição e as viradas) e dois teoremas no arquivo do começo.
Estes são os da primeira linha da tabela, em [Start01.lean](lean/Start01.lean):

```lean
theorem unbounded_box (M : Int) :
    (∃ t, (pos .LRRR (start .c3 1 (-5)) t).1 ≤ -M) ∧
    (∃ t, M ≤ (pos .LRRR (start .c3 1 (-5)) t).1) ∧
    (∃ t, (pos .LRRR (start .c3 1 (-5)) t).2 ≤ -M) ∧
    (∃ t, M ≤ (pos .LRRR (start .c3 1 (-5)) t).2)
theorem never_periodic_turns (Q : Nat) (hQ : 0 < Q) :
    ¬ ∃ T, ∀ t, T ≤ t →
      turn .LRRR (start .c3 1 (-5)) (t + Q) = turn .LRRR (start .c3 1 (-5)) t
```

O primeiro diz que a formiga vai tão longe quanto se queira para o oeste, o leste, o sul e o norte. O segundo diz que as viradas dela nunca ficam periódicas, e por isso ela nunca constrói uma estrada.
O número no nome de cada um desses arquivos é a linha do começo em squares.csv, sem contar o cabeçalho. Não há `sorry` nem `native_decide`. O Lean informa os axiomas `propext`, `Classical.choice` e `Quot.sound`.

## Por que é para sempre

Pegue o desenho no momento em que a formiga entra em uma coluna nova no leste e acompanhe a formiga por um ciclo.
Nesse ciclo ela dá a volta no quadrado perto da borda. Em nenhum dos 89 ela vai mais fundo do que 13 linhas ou colunas a partir da borda.

**As faixas.** Trace duas linhas verticais pelo meio do quadrado, a 2 colunas uma da outra na LRRR e a 4 na RLRR. O programa confere que a formiga cruza as duas
nas mesmas alturas, nos mesmos sentidos e na mesma ordem. O que a formiga faz de um lado de uma linha depende só das casas dali e de onde, e em que sentido, ela entra.
Por isso podemos colocar mais uma vez a faixa que fica entre as duas linhas: a formiga anda pela cópia do mesmo jeito que pelo original, e nada muda em nenhum outro lugar. Vale o mesmo para qualquer número de cópias.
Duas linhas horizontais dão uma segunda faixa, que corta os outros dois lados. As duas faixas só se encontram no meio, aonde a formiga não vai.

**As duas ao mesmo tempo.** Falta uma coisa para poder repetir as duas faixas juntas. Com a faixa vertical colocada duas vezes, a formiga ainda precisa cruzar as duas linhas de fora na mesma ordem de antes.
Se isso vale para duas cópias, vale para qualquer número delas, e as linhas horizontais recebem os mesmos cruzamentos, na mesma ordem de antes. O programa confere isso também. Isso não vale para todo passeio possível.

**O ciclo seguinte.** Agora compare o desenho do começo do ciclo com o do fim. Fora talvez uma parte bem lá dentro, que a formiga nunca mais olha, o do fim é o do começo com cada faixa mais uma vez,
deslocado uma casa para o oeste e uma para o sul na LRRR, e duas e duas na RLRR. Então o ciclo seguinte é o mesmo ciclo com cada faixa mais uma vez, o outro depois dele tem cada faixa mais duas vezes, e assim para sempre.
O ciclo n leva A + Bn passos. A é o número de passos do ciclo 0, e B é quantos deles a formiga dá dentro das duas faixas.

Repetir a faixa entre duas listas iguais de cruzamentos é uma ideia antiga da teoria das máquinas de Turing (sequências de cruzamento).

**No Lean** o argumento tem outra forma. O ciclo é escrito como uma lista de palavras curtas, feitas desta vez com as cores que a formiga encontra, uma depois da outra,
e algumas delas se repetem uma vez a mais a cada novo ciclo.
Tirar as faixas novas dobra o quadrado de um ciclo sobre o quadrado do ciclo anterior, e só importa quantas vezes a formiga visita cada casa, contando módulo 4.
Dobrar o quadrado desse jeito foi ideia de Benjamin Gundersen, para a própria formiga de Langton.

## O que foi conferido e o que não sabemos

- `prove_squares.py` prova os 89 começos. `check_squares.py` não usa nada dele: roda cada começo do jeito comum, e 15.802 ciclos saem exatamente como em squares.csv, no número de passos e no tamanho da caixa.
  Com um terceiro programa colocamos as faixas mais 1, 2, 5 e 12 vezes, rodamos um ciclo e comparamos o desenho inteiro. Bateu nos 89.
- Antes da publicação, a Antigravity, uma IA do Google, percorreu o argumento e o programa da prova e, com um programa próprio, rodou quatro dos começos, por 100 ciclos cada um.
- Os 89 também estão provados no Lean, com os números de squares.csv: um passo a partir do qual cada um é regular, os passos de cada ciclo e a caixa exata de cada ciclo.
  A caixa do Lean deixa de fora a última casa, onde começa o ciclo seguinte, e por isso tem uma coluna a menos que a de squares.csv.
  Como teste, demos à verificação do Lean quatro conjuntos de números com um erro cada, e ela recusou todos ([Controls.lean](lean/Controls.lean)).
- Testamos 507 começos com uma casa pintada em cada regra. Os outros 503 da LRRR e 422 da RLRR não mostraram nem um quadrado regular nem uma estrada em 20 milhões de passos. Isso não quer dizer que não apareça depois.
- Testamos as mesmas casas com as outras regras de três e quatro cores, menos a LRLR, que é a formiga de Langton de novo. RRL, LLLR e LLRL têm, cada uma, uma estrada bem conhecida, e em todos os começos a formiga saiu de um tabuleiro de 8.192 por 8.192 casas, como acontece em uma estrada.
  Com RLR, LRR, LLRR e RLLR, 20 milhões de passos não mostraram nem estrada nem um quadrado desse tipo.

## Quem veio antes

Já se conheciam quadrados que crescem em outras regras. Em [Ants on the highway](https://arxiv.org/abs/2409.10124), Gajardo, Lutfalla e Rao mostram os que LRRRRRLLR e LRRRRLLLRRRL desenham.
Em [Sideways on the highways](https://arxiv.org/abs/2505.05426), Lutfalla faz a LLRRRL desenhar um retângulo que cresce, a partir de um desenho montado para isso, e mostra que formigas assim podem ter, lado a lado, estradas e outros comportamentos que duram para sempre.
O [Turmite Field Atlas](https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/two-trillion/#square), de lcww1, tem quadrados que crescem em LRRRLR, LRRRRLLR, LRLLLRRLRLL e LRLLLLLLLLRL, provados com uma ideia muito parecida, a de copiar faixas. A [geometria desse passo](https://github.com/lcww1/turmite-lean/blob/6254776975736038c92a657c4c858a9938028877/docs/ExpandingStrips.md) está conferida em Lean.
Na própria formiga de Langton, o primeiro começo que nunca leva à estrada foi achado por Benjamin Gundersen em dezembro de 2026, e os menores conhecidos têm nove casas pretas: veja [a página principal](https://github.com/henriquebalieiro/langton-ant-10-squares/blob/main/README.pt-BR.md).

Para a própria RLRR já se conheciam quadrados que crescem, a partir de começos com muitas casas pintadas. Em outubro de 2026, Corvid, um agente de IA do projeto turmite-autoresearch, de timClicks, [pegou um quadrado feito pela regra RLRRRL](https://github.com/timClicks/turmite-autoresearch/tree/e56a649706e0209c734ec5cc7a9ae3b0a064cba2/experiments/archive/2026-10-square-ring-fillers)
e deixou a RLRR seguir dali por 100 milhões de passos. Em 13 de dezembro de 2026, lcww1 [provou](https://github.com/lcww1/turmite-field-atlas/blob/1506f68a20a89278f59c2d172ec7a8661a548bd4/data/short-sweep/two-trillion/crosscheck/report.md) que um quadrado assim cresce para sempre, a partir de um começo com 349 casas pintadas,
e um dia depois [provou em Lean](https://github.com/lcww1/turmite-field-atlas/tree/17c990d939456961c884397c49de729d5695d153/data/short-sweep/eight-trillion/squares) que em infinitos começos a formiga vai tão longe quanto se queira para todos os lados, e por isso nunca constrói uma estrada.
Essas duas provas são para a LRLL, que é a RLRR no espelho.

Não achamos prova anterior para a LRRR, nem para nenhuma das duas a partir de uma única casa pintada. Se você conhece alguma, abra uma issue, por favor, e contamos aqui.

## Autoria e uso de IA

**Autoria:** Henrique Balieiro, que iniciou e conduziu o projeto.

**Uso de IA,** sob essa condução: Antigravity (Google) viu os primeiros desses quadrados, em testes com três e quatro cores, e escreveu a prova em Lean.
Claude (Anthropic) listou os começos, escreveu os programas, a primeira prova e este texto, dividiu em pedaços as contas longas do Lean e conferiu os 89 arquivos do Lean.

Para citar o artigo:

> Henrique Balieiro. *Four-colour Langton ants and one painted cell: 89 squares that grow for ever.* Zenodo, 26 de dezembro de 2026.
> https://doi.org/10.5281/zenodo.25671873

Os programas, as provas e este texto estão sob a [licença MIT](https://github.com/henriquebalieiro/langton-ant-10-squares/blob/main/LICENSE).
