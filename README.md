<h1 align="center">
  <img src="artwork/williams.webp" width="100%" alt="Williams Numbers: two mirrored families of gold arcs on midnight blue">
</h1>

<p align="center">
  <strong>Daniele Cappello</strong><br>
  <em>Counting Williams numbers for almost all weights</em><br>
  With UNICO/NOUS, the research framework designed and directed by the author
</p>

<p align="center">
  <strong><a href="https://github.com/Solarys431/williams-almost-all-weights-lean/releases/download/v0.11.0/williams.pdf">English paper (PDF)</a></strong> &nbsp;·&nbsp;
  <strong><a href="https://github.com/Solarys431/williams-almost-all-weights-lean/releases/download/v0.11.0/williams_it.pdf">Articolo in italiano (PDF)</a></strong> &nbsp;·&nbsp;
  <a href="https://hexagonmath.org/2612.06002v1">Hexagon 2612.06002v1</a>
</p>

<p align="center">
  <a href="lean/">Lean project</a> &nbsp;·&nbsp;
  <a href="lean/IntegerSpec.lean#L264">Statements</a> &nbsp;·&nbsp;
  <a href="lean/IntegerConclusion.lean#L17">Proofs</a> &nbsp;·&nbsp;
  <a href="lean/Audit/README.md">Reproduce the checks</a> &nbsp;·&nbsp;
  <a href="lean/formalization.yaml">Formalization metadata</a> &nbsp;·&nbsp;
  <a href="lean/Audit/Comparator.json">Linux report</a>
</p>

*Both links download the full 12-page manuscripts from the release.*

**How often can a composite number meet two divisibility conditions at once?**
For a positive integer $a$, a squarefree composite $n$ different from $a$ is an
$a$-Williams number if every prime divisor $p$ of $n$ satisfies both

$$
p-a \mid n-a, \qquad p+a \mid n+a.
$$

> **Preprint 0.11 · 22 December 2026 · Partial formalization**<br>
> The paper assumes GRH for Dirichlet $L$-functions. Lean verifies the lower
> bound with additional analytic inputs. All twelve statements of this
> module port passed the Linux Comparator. This is not a proof of the lower
> bound from GRH alone or an official registry decision.

## What is counted

Fix $0<\tau<1$. For a large integer $X$, the paper considers the weights from
$1$ through

$$
Y=\left\lfloor\left(\frac{\tau\log X}{\log\log X}\right)^{1/\tau}\right\rfloor.
$$

For all but $o(Y)$ of these weights the paper constructs disjoint families,
each containing $X^{1-\tau+o(1)}$ integers $n\le X$. Each prime divisor satisfies
$p>a$ and the stronger condition $p^2-a^2\mid n-p$. The number of distinct
prime factors is odd and lies in a window around $1+Y^\tau$.

The exponent is sharp **with the lower cutoff on the number of prime factors**.
The unrestricted count is a different question. Almost all weights need not
include any particular one. In particular, this is not a proof for $a=1$
or of infinitely many examples for any prescribed weight.

## What Lean verifies

The [statement file](lean/IntegerSpec.lean) imports only Mathlib. It includes the
two auxiliary files described in Section 7 of the paper, now inlined.
See the [map of all twelve results](lean/formalization.yaml) for hypotheses,
sources and scope. The three unconditional bounds are distinct from the
nine conditional implications. The main count assumes Dirichlet GRH, the
initial-interval cube bound and the simultaneous friability estimates.

| Question | Entry point | Inputs |
|:--|:--|:--|
| How many integers can have at least the required number of prime factors? | [sharp_upper](lean/SharpWindow.lean#L18) | No analytic hypothesis |
| Can one get a prime supply outside a negligible set of shifts? | [integer_supply](lean/IntegerConclusion.lean#L17) | Two analytic estimates |
| Do qualifying weights have natural density one? | [integer_density](lean/IntegerConclusion.lean#L50) | The same two estimates and Dirichlet GRH |
| Can one count disjoint families below a common height? | [integer_count](lean/IntegerConclusion.lean#L55) | The same two estimates and Dirichlet GRH |

Read the two estimates directly: [InitialU3](lean/InitialCompare.lean#L18)
controls the von Mangoldt weight on initial intervals; [FriableForms](lean/FriablePass.lean#L18)
concerns simultaneous smoothness on systems of integer linear forms.
Section 2 derives the inputs from the literature, including
[Tao and Teräväinen](https://doi.org/10.4171/JEMS/1404) and
[Lachand](https://doi.org/10.4064/aa8153-9-2017).
The code does not prove those estimates or import a proof of
[Dirichlet GRH](lean/Korselt/Ipotesi.lean#L23).
See [Strong](lean/StrongProducts.lean#L15), [Capped](lean/CountProducts.lean#L14)
and [Good](lean/DensitaWilliams.lean#L37) for the conditions inside the conclusions.
Section 7 explains the scope and the alternative sufficient hypotheses.

## Context and attribution

[Echi](https://mathreports.ca/article/williams-numbers/) introduced the weighted
question. [Bouallègue, Echi and Pinch](https://doi.org/10.1142/S1793042110002922)
proposed a restriction on admissible weights.
[Shunia](https://hexagonmath.org/2612.04961v2) treats weight one.
We adapt ideas from his character argument and auxiliary-prime construction;
we do not rely on his existence theorem.

### Human direction and AI contributions

Daniele Cappello conceived and directed UNICO/NOUS, a human-led research
framework built on collaboration among multiple artificial intelligence systems.

He defined the research objectives, guided the lines of inquiry, coordinated
the mathematical exploration and encouraged repeated critical scrutiny of
the proposed solutions.

AI systems carried out most of the work of developing the mathematical
arguments, formalizing them in Lean and drafting the manuscript.

The human contribution consisted of designing the research framework and
directing and coordinating the project. The author does not claim to have
personally studied or verified the mathematical proof in full.

<details>
<summary>Dichiarazione in italiano</summary>

Daniele Cappello ha concepito e diretto UNICO/NOUS, un sistema di ricerca a direzione umana basato sulla collaborazione tra molteplici sistemi di intelligenza artificiale.

Ha definito gli obiettivi della ricerca, orientato le linee di indagine, coordinato il processo di esplorazione matematica e promosso ripetute verifiche critiche delle soluzioni proposte.

Lo sviluppo delle argomentazioni matematiche, la formalizzazione in Lean e la redazione del manoscritto sono stati svolti prevalentemente dai sistemi di intelligenza artificiale.

Il contributo umano riguarda l'ideazione del sistema di ricerca, la direzione e il coordinamento del progetto. L'autore non dichiara di aver personalmente studiato o verificato integralmente la dimostrazione matematica.

</details>

The [formalization metadata](lean/formalization.yaml) describe the roles of
the OpenAI and Anthropic systems used in this project.
The paper has not undergone independent human peer review. The checks do not
establish novelty or certify the correspondence between mathematics and code.

The cover, generated with OpenAI's image tool, evokes the two signs.
It is an illustration, not a diagram of the proof.

## Editions and licensing

The [English source](https://github.com/Solarys431/williams-almost-all-weights-lean/releases/download/v0.11.0/williams.tex) is the text deposited on Hexagon.
The [Italian translation](https://github.com/Solarys431/williams-almost-all-weights-lean/releases/download/v0.11.0/williams_it.tex) is provided for readers;
the English text is authoritative. Cite [Hexagon 2612.06002v1](https://hexagonmath.org/2612.06002v1)
for the paper and the exact Git revision for the formalization.

All files in this repository snapshot are licensed under [Apache-2.0](LICENSE).
The four manuscript files are distributed separately as
[release attachments](https://github.com/Solarys431/williams-almost-all-weights-lean/releases/tag/v0.11.0)
under [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/).
They are not part of this source tree.
The Hexagon deposit has its own [HEX 1.0 terms](https://hexagonmath.org/licenses/nonexclusive-distrib/1.0/).
The UNICO/NOUS research framework itself is not distributed here.
Cited works and dependencies retain their respective licences.
