# Blueprint: sharp growth rates in Erdős's equal-gcd problem

This blueprint describes the arithmetic transfers in the Lean development and
names the declarations for each step. Codex wrote it from the Lean sources.
The transfers use the finiteness of the uniform sunflower base. OpenAI's
vendored fixed-base sunflower theorem supplies this bound and makes all five
results unconditional. The Lean development is the proof of record.

**Conventions.** Fix `r ≥ 3`. A sunflower consists of `r` distinct sets with
the same pairwise intersection. Let `S_r(m)` be the largest size of an
`r`-sunflower-free family of `m`-element sets and let
`b_r = sup_{m ≥ 1} S_r(m)^(1/m)`. We use `f_r(N)` for the largest admissible
subset of `{1, …, N}` in the catalog problem. In the strong variant,
`H_r(k)` is the largest family of positive integers with `Ω(a) = k` that
avoids `r` members of common pairwise gcd `d` whose quotients by `d` are
all coprime to `d`. All logarithms are natural.

## 1. The uniform sunflower base

`Statement.lean` defines the two admissibility conditions. In `OptimalBase.lean`,
`baseCandidates` collects the roots `|F|^(1/m)` for positive `m`, and
`optimalBase` is their supremum. Every finite family can be relabeled on a
finite set of natural numbers without changing its intersections, so using
`ℕ` as the ground set gives the same supremum. Once the candidates are bounded,
`card_le_optimalBase_pow_of_any` yields `|F| ≤ b_r^m` on any ground set.
For `m = 0` the only possible member is the empty set. Two distinct singletons
show `b_r ≥ 2` (`two_mem_baseCandidates`).

`Padding.lean` and `OptimalPadding.lean` use the fresh-point padding from
Sunder, Kumrawat and Cheri, Lemma 4.1. Each set of size at most `m` gets its
own disjoint set of fresh points to reach size `m`. The map preserves the
family cardinality and takes each pairwise intersection of distinct sets to
its image under the natural inclusion of the old ground set, so
the same bound applies to families of sets of size at most `m`.

## 2. The upper bound for the catalog problem

For sufficiently large `N`, put `L = log N` and choose
`y = ⌊L/(log L)^3⌋ ≥ 1`. Use Erdős's small- and large-prime split
and group the admissible integers by the vector of valuations at primes at
most `y`. There are at most
`(1 + ⌊L/log 2⌋)^y` such profiles, because `2^v_p(a) ≤ a ≤ N` for each prime
exponent. In a fixed profile, encode an integer `a` by the pairs `(p,j)` with
`p > y` and `0 ≤ j < v_p(a)`. This is injective within that profile. The
intersection of two encodings is the large-prime encoding of their gcd, and
the small-prime part of the gcd is fixed. A sunflower of encodings would
therefore give a forbidden tuple of integers. These are the steps in
`Layers.lean`, in particular `layersAbove_inj` and
`gcd_eq_of_layersAbove_inter_eq`. This is the prime-power layer identity of
Sunder, Kumrawat and Cheri, §2, restricted to primes above `y`.
[Erdős 1964, display (7)](https://users.renyi.hu/~p_erdos/1964-10.pdf) ·
[Sunder, Kumrawat and Cheri, §2 and Lemma 4.1](https://hrishis18.github.io/gcd-sunflower-paper/gcd_sunflower_obstruction.pdf?v=20260428)

Each encoding has at most `m = ⌊L/log(y+1)⌋` points because every counted prime
factor is at least `y+1`. Applying the padding bound inside each profile gives
`f_r(N) ≤ (1 + ⌊L/log 2⌋)^y b_r^m`. The finite step is
`f_le_profile_real_bound` in `FiniteBound.lean` with `cutoff_bounds` in
`Cutoff.lean`. With the sharper choice of `y` above, the log of the profile factor is
`O(L/(log L)^2) = o(L/log L)`, while `m/(L/log L) → 1`.
`eventually_cutoff_bound` in `UpperAsymptotic.lean` and
`eventually_normalizedLog_le` in `SharpUpper.lean` turn these estimates into
the inequality `limsup_{N → ∞} log f_r(N) · log log N / log N ≤ log b_r`.
`Transfer.lean` also proves the eventual power upper bound directly from a
uniform exponential sunflower bound.

## 3. The matching lower bound for the catalog problem

Use Abbott's disjoint product and prime-block transfer. Take a nonempty
`r`-sunflower-free family `F` of `m ≥ 1` element sets on `D` points.
Make `t` disjoint copies of its ground set and form all unions of one member
from each copy. The family has `|F|^t` members, each of size `mt`. It is still
sunflower-free. In a sunflower of these unions, consider any block. If a
component repeats twice, then it equals the common intersection in that block.
Every other component contains that intersection and has the same size, so
all components in the block are equal. Otherwise the `r` components give a
sunflower in `F`. Every block would thus be constant, contrary to the unions
being distinct. This is `uniformBlockProduct_free` in `Lower.lean`.

Label the `Dt` points by distinct primes at most `X` and send each set to the
product of its labels. Products are distinct by unique factorization, and gcd
corresponds to intersection (`primeProduct_injective` and `gcd_primeProduct`
in `Lower/PrimeEncoding.lean`). If `X^(mt) ≤ N` this proves
`|F|^t ≤ f_r(N)` (`pow_card_le_f_of_prime_cutoff`). With
`t = ⌊(1−δ)L/(m log L)⌋` and `X = ⌊4(D+1)L⌋`, for fixed `0 < δ < 1`,
the Chebyshev bound supplies at least `Dt` primes up to `X` and
`mt log X ≤ L` for large `N`. See `eventually_lowerPrimeCutoff` in
`Lower/PrimeGrowth.lean`.

The normalized logarithm therefore has lower limit at least
`(1−δ) log |F|/m`. Let `δ` decrease to zero and choose `F` whose root
`|F|^(1/m)` approaches `b_r` from below. `eventually_normalizedLog_gt` makes
this argument for each number below `log b_r`. Together with the upper
bound this gives `tendsto_normalizedLog` in `SharpLimit.lean`.
[Abbott 1966, Theorem 1 and display (7)](https://doi.org/10.4153/CMB-1966-019-1)

## 4. The explicit strong upper bound

The compared theorem `Erdos535.erdos_535_strong_explicit` states
`H_r(k) ≤ (1 + b_r)^k` for every `k : ℕ`, including `k = 0`. The existential
strong bound uses `1 + b_r` as its witness.

Write `b = b_r` and fix a finite admissible family with `Ω(a) = k`. For each
prime in its support, independently select an exponent `j` with weight
`b/(1+b)^j` for `1 ≤ j ≤ k`. Assign the remaining weight `(1+b)^(-k)` to
zero. Keep an integer `a` when all the selected exponents on its support
agree with its valuations. An integer with `m(a)` distinct prime factors
survives with probability `b^m(a)/(1+b)^k`.

For a given selection, the prime support determines the kept integer.
A sunflower of supports would give equal gcds and quotients coprime to that
gcd, since all primes in the common support have the same selected exponent.
Thus at most `b^m` kept integers have support size `m`. Assigning score
`b^(-m)` to each such integer, the total score is at most `k+1` for every
selection. The expected score is `|A|/(1+b)^k`. See `sum_choiceWeight_matching`
in `StrongWeights.lean` and `strong_weighted_bound` in `StrongWeighted.lean`.

Relabel primes into disjoint blocks and multiply one admissible integer from
each block. The product family stays admissible. If two coordinates in one
block repeat in a forbidden tuple, their common gcd on that block has the
full prime-factor count of that coordinate. It divides every coordinate,
all of which have the same prime-factor count, so every coordinate in the
block equals it. If all coordinates in a block are distinct, the tuple
projects to a forbidden tuple there. Thus a forbidden tuple would be constant
in every block. This is `strong_product` in `StrongProduct.lean`.

Using `t` copies of `A` gives `|A|^t ≤ (tk+1)(1+b)^(tk)`. Taking `t`-th roots
and sending `t` to infinity gives the bound on `|A|`, then on `H_r(k)`.
The Lean declarations are `strong_bound_of_polynomial_bound` and
`strongExtremal_le`.

## 5. The matching strong lower bound

For `k ≥ 1` and `1 ≤ m ≤ k`, start with an `r`-sunflower-free family of
`m`-element supports, label the
points by primes, and use all positive exponent assignments with total `k` on
each support. The resulting integers are distinct and have `Ω(a) = k`.
If a forbidden tuple repeats a support, its gcd has that full support, and
every support in the tuple must equal it. Coprimality of each quotient and
the gcd then forces all the exponents to agree with the gcd, so the integers
would be equal. If there is no repetition, the supports would form a
sunflower. Thus each such family gives `|F| binom(k−1,m−1)` integers.
`exists_strong_family_of_uniform` in `StrongLower.lean` uses the assignment
count from `CompositionCount.lean`.

For `1 < u < b_r`, choose a family of some width `d ≥ 1` with root above `u`.
Use `⌊m/d⌋` disjoint copies and pad to width `m`. This gives families of size
at least `c u^m` at each width for the fixed `c = u^(-d)`. The largest of the
`k` terms `u^m binom(k−1,m−1)` is at least their sum divided by `k`, namely
`u(1+u)^(k−1)/k`. Using just the width that attains this term gives
`H_r(k) ≥ c u(1+u)^(k−1)/k` (`StrongLowerEnvelope.lean`). The `k`-th root of
the lower bound tends to `1+u`. Let `u` increase to `b_r` and apply the upper
bound. See `tendsto_strongExtremal_root` in `StrongLimit.lean`. Any base that
bounds `H_r(k)^(1/k)` for every positive `k` must be at least the limit `1 + b_r`.

## 6. Assembly and dependency

`FinalAssembly.lean` uses OpenAI's
`OAI.Combinatorics.Sunflower.erdosRadoSunflower` to obtain a finite base
`C_r ≥ 1` with `S_r(m) ≤ C_r^m` at every width. The lemma
`bddAbove_of_uniformSunflowerBound` bounds each candidate for `b_r` by
`C_r`. The assembly then applies the transfers to obtain the two limits,
the catalog upper bound, and the two strong upper bounds in `Solution.lean`.
For `erdos_535_strong_explicit` it applies `strongExtremal_le` with the
boundedness of `baseCandidates r`.

The sunflower theorem accompanies OpenAI's unrefereed preprint
*An exponential bound for sunflowers* (24 November 2026). This repository uses
the Lean source from `openai/math` at public commit
`3344da59991ed94f9ba711217b29c1d760badfa6` under Apache-2.0. OpenAI
attributes the upstream manuscript and supporting proof artifacts to an
unnamed internal model. [Preprint](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf) ·
[Upstream Lean theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Sunflower/FixedBase.lean#L38-L45) ·
[Upstream license](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/LICENSE) ·
[Vendored source files](../vendor/OAI/FILES.txt)

The transitive imports also include vendored source from the two libraries
at OpenAI's pinned revisions. [Lemmata](../vendor/Lemmata/README.md) ·
[FixedPointTheorems](../vendor/FixedPointTheorems/README.md)

The five `Solution` theorems use only `propext`, `Classical.choice`, and
`Quot.sound`. Two vendored proofs, `blockPrinter_meter` and
`meter_scopedFlags`, differ from upstream so that each kernel Comparator runs
can check them. Both keep their upstream statements, and the OpenAI
provenance README describes the edits.
[OpenAI port notes](../vendor/OAI/README.md)
