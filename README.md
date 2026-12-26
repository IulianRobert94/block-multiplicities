# Prime multiplicities in products of long integer blocks

**Iulian Robert Andrei**  
Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

[Paper](paper/high-powers.pdf) · [LaTeX](paper/high-powers.tex) · [Erdős problem 930](https://www.erdosproblems.com/930) · [Original question, page 28](https://users.renyi.hu/~p_erdos/1976-39.pdf#page=4)

Fix a positive integer $r$ and multiply together $r$ blocks of consecutive positive integers. Count each term once per block containing it. Write $K$ for the maximum block length and $Z$ for the product of the primes above $K/2$ that occur in the total product with multiplicity between $1$ and $r$.

* For any $ε>0$, one has $\log Z>(1/2-ε)K$ when all lengths are sufficiently large in terms of $r,ε$.
* The constant $1/2$ is optimal even for disjoint blocks.
* If every length is at least $256r$ and the largest is sufficiently large in terms of $r$, then $\log Z>K/5$.

This rules out all perfect powers of exponent $e>r$ under the third set of hypotheses. For two blocks this leaves the square case. Erdős's general question for $2≤e≤r$ remains open here.

## Lean verification

Lean 4.36.0 with the companion [ShortBlocks development](https://github.com/IulianRobert94/growing-radicals/tree/aea6ffbe8d6de23a9d1341a77de5df9f4bcaf237), whose dependency is [abc-lean at revision 6b1a33c](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16). The manifest fixes both revisions. The default build includes both the lower bound and its sharpness.

| File | Result |
|---|---|
| [BlockWitness](BlockWitness.lean) | Kummer's carry formula supplies a multiple of the entire prime power inside one block. |
| [BlockWeight](BlockWeight.lean) | Fixed-length powerful-part estimate from `Erdos367.erdos_367.parts.i` and covering of long blocks. |
| [BlockControl](BlockControl.lean) | Binomial comparisons and aggregate bound. |
| [BlockPrimes](BlockPrimes.lean) | The prime number theorem in a final interval of length $K/2$. |
| [SharpRadical](SharpRadical.lean) | Quantitative bound and its two main forms. |
| [RadicalSharpness](RadicalSharpness.lean) | Sharpness for disjoint intervals. |
| [HighPowers](HighPowers.lean) | Prime multiplicity and power-exclusion statements. |

The eight declarations audited by `#print axioms` use only `propext`, `Classical.choice`, and `Quot.sound`. No numerical search enters the proof. The threshold on $K$ is existential.

[Statements and audit](verification/Lean.txt) · [Verification file](verification/Audit.lean)

```sh
lake build
lake env lean verification/Audit.lean
```

[GitHub Actions](https://github.com/IulianRobert94/block-multiplicities/actions) · [Software Heritage origin](https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/IulianRobert94/block-multiplicities) · [Bibliographic record](PRIORITY.md)

OpenAI Codex was used as a research, proof development, verification and writing tool.
