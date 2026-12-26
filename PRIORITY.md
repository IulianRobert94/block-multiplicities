# Scope, statements and prior work

**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

The literature search and statement comparison were carried out on 26 December 2026. OpenAI Codex assisted as a research and verification tool.

## What the proof covers

For each fixed number $r$ of blocks, all exponents greater than $r$ are excluded once every block is long enough. The proof admits overlaps. A quantitative form controls the product of primes above half the maximum length whose total multiplicity lies from 1 through $r$. The coefficient $1/2$ in its logarithmic lower bound is sharp even for disjoint blocks. The threshold is existential.

The [original question, p. 28, display (9)](https://users.renyi.hu/~p_erdos/1976-39.pdf#page=4), [catalogue](https://www.erdosproblems.com/930) and [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/930.lean) require every exponent at least two for disjoint blocks. Compare [HighBlocks.high_powers](HighPowers.lean) and [the eight audited statements](verification/Lean.txt). For two blocks this leaves the square case. For any fixed $r$ at least two the range from 2 through $r$ remains here.

## Sources and comparisons

- The theorem of Erdős and Selfridge in Illinois Journal of Mathematics 19 (1975), 292–301 treats a single block. It is a historical comparison only.
- Skałba's [2003 construction](https://doi.org/10.4064/cm98-1-1) and the [2019 result](https://doi.org/10.1142/S1793042118501749), see also [zbMATH 1454.11007](https://zbmath.org/7024198), allow the number of blocks to vary for a fixed length. Here we fix the number of blocks.
- I also checked work on [equal prime supports](https://hexagonmath.org/pdf/2611.00599v1) and on [simple primes in single consecutive products](https://hexagonmath.org/pdf/2612.03045v2#page=108), as well as searches for high powers, disjoint blocks, prime multiplicities, and the formal statement of 930. The questions differ in their use of supports and multiplicities.
- The [fixed-length upper estimate for 367(i)](https://github.com/IulianRobert94/growing-radicals/tree/aea6ffbe8d6de23a9d1341a77de5df9f4bcaf237/Catalogue.lean) is a proved input. The [companion review](https://github.com/IulianRobert94/growing-radicals/tree/aea6ffbe8d6de23a9d1341a77de5df9f4bcaf237/PRIORITY.md) includes Guillabert, Liu, Høystad and other earlier work. The exact [Sernau arithmetic dependency](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16) and Mathlib prime number theorem are built from the pinned manifest.

I did not locate an earlier statement of this sharp multi-block estimate in the sources checked. This search does not certify worldwide priority.

## Public record

The initial public version is dated 26 December 2026. See the [commit history](https://github.com/IulianRobert94/block-multiplicities/commits/main/) for the timestamp and [GitHub Actions](https://github.com/IulianRobert94/block-multiplicities/actions) for the status of the public verification. A public timestamp establishes availability of this version. Worldwide priority requires separate bibliographic evidence.
