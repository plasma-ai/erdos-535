# Erdős Problem 535: sets without r equal pairwise gcds

This Lean 4 project proves the conjectured upper bound and the sharp growth rate for [Erdős Problem 535](https://www.erdosproblems.com/535), as cataloged by Thomas F. Bloom. For `r ≥ 3`, let `f_r(N)` be the largest size of a subset of `{1, …, N}` with no `r` elements whose pairwise greatest common divisors are all equal. The catalog asks for an estimate of `f_r(N)`, and Erdős conjectured that his lower bound `N^{c/log log N}` is also an upper bound. Lean proves this upper bound. It also proves that `log f_r(N) · log log N / log N` tends to `log b_r`, where `b_r ≥ r − 1` is the optimal exponential base for families of `m`-element sets without an `r`-sunflower. Thus `f_r(N) = N^{(log b_r + o(1))/log log N}`, which determines the order Erdős conjectured and answers his 1964 question about the normalized limit. For Erdős's stronger 1973 variant, Lean proves the conjectured exponential bound, the root limit `1 + b_r`, and the bound `(1 + b_r)^k` for every `k`. The answers are stated through the sunflower constant `b_r`. Its numerical value is a separate question, which this project does not address.

In the strong variant, `H_r(k)` is the largest size of a set of positive integers, each with exactly `k` prime factors counted with multiplicity, with no `r` members `a_i` that have a common pairwise gcd `d` and satisfy `gcd(a_i/d, d) = 1` for every `i`. Let `S_r(m)` be the largest size of a family of `m`-element sets with no `r` members whose pairwise intersections are all equal, and let `b_r = sup_{m ≥ 1} S_r(m)^{1/m}`. Comparator selects the following five results for every `r ≥ 3`.

```
f_r(N) ≤ N^{c/log log N} for some c > 0 and all large N,
log f_r(N) · log log N / log N → log b_r              as N → ∞,
H_r(k) ≤ c_r^k                                        for some c_r > 0 and every k,
H_r(k)^{1/k} → 1 + b_r                                as k → ∞,
H_r(k) ≤ (1 + b_r)^k                                  for every k.
```

The existential upper bounds prove `erdos_535` and `erdos_535.variants.sunflower_strong` from Formal Conjectures. The strong proof supplies `1 + b_r` as its witness. `Erdos535.erdos_535_strong_explicit` proves the bound with this base for every `k : ℕ`, including `k = 0`. The strong root limit makes this base optimal. The proofs use OpenAI's Lean proof of its fixed-base sunflower theorem, vendored here, so all five results are unconditional.

The catalog upper bound follows from Erdős's 1964 reduction and OpenAI's sunflower theorem of 24 November 2026. Lynn Hughes's and Kenta Kitamura's earlier public Lean formalizations prove it, and Kitamura's also proves the existential strong bound, as described below. The two limits and the explicit strong bound are Plasma AI's results. Plasma AI developed the Lean formalization with AI agents under human direction. Codex (`gpt-6.2-sol`, `gpt-6.2-astra`) assisted with the Lean implementation, the vendored-source port and build recovery, and wrote the blueprint from the Lean sources. The project also used Claude Code (`claude-opus-5-5`, `claude-fable-5-2`), without a task-by-task attribution. Plasma AI has reviewed the statements internally. `formalization.yaml` records the known models and tools for each phase.

This formalization has been [registered in Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000192).

## The argument

For `f_r(N)`, group integers by their small-prime valuations. Within each group, pairwise intersections of the large-prime layers encode the gcds. A sharper cutoff in Erdős's 1964 split gives the upper bound with leading coefficient `log b_r`. Abbott's 1966 product construction on disjoint prime blocks gives the matching lower bound. For the strong variant, fix one exponent per prime at random and count the surviving supports by their size. Taking products on disjoint prime sets removes the polynomial loss from this upper bound. The lower bound uses the largest binomial term from distributing the total exponent `k` over a sunflower-free family of supports. `blueprint/proof.md` gives the details and names the Lean declarations.

## Literature and scope

Erdős posed the extremal question in 1962, Problem 14, under the notation `A_k(n)`, with `k` in the role of `r`. He recorded Schinzel's communicated upper bound for three integers and a lower bound obtained from Moser's related problem on the gcd of each `r`-subset. Erdős returned to the problem in 1964. Bloom's catalog lists Erdős's 1969, 1970 and 1973 accounts as its source entries. [Erdős 1962, pp. 236–238](https://users.renyi.hu/~p_erdos/1962-23.pdf#page=9) · [Erdős 1969](https://users.renyi.hu/~p_erdos/1969-14.pdf) · [Erdős 1970](https://users.renyi.hu/~p_erdos/1970-21.pdf) · [Bloom's indexed catalog](https://www.erdosproblems.com/search_bib/Er73/open)

Erdős's 1964 display (4) gives `N^{c_r/log log N} < f_r(N) + 1 < N^{3/4+ε}` for some `c_r > 0`, any fixed `ε > 0` and sufficiently large `N`. His forcing threshold is `f_r(N) + 1`. A smaller positive lower-bound constant absorbs the additive one. Display (7) states the bound that the 1960 Erdős–Rado sunflower conjecture would give, and the paragraph after it sketches the proof with a split at `log N`. Display (8) asks for the normalized arithmetic limit. Erdős's 1973 survey reports that Abbott and Hanson (1970) improved the upper exponent to `1/2+o(1)`. Abbott (1966) proved the disjoint product bound in Theorem 1 and gave the prime-block transfer in display (7), which yields the normalized liminf bound `log b_r` after taking the supremum over uniform widths. Abbott and Gardner (1967) recall the fixed-`r` estimates and treat a growing-`r` regime. [Erdős 1964](https://users.renyi.hu/~p_erdos/1964-10.pdf) · [Erdős and Rado 1960](https://users.renyi.hu/~p_erdos/1960-04.pdf) · [Abbott and Hanson 1970](https://doi.org/10.1112/blms/2.3.324) · [Erdős 1973, §4](https://users.renyi.hu/~p_erdos/1973-21.pdf#page=7) · [Abbott 1966](https://doi.org/10.4153/CMB-1966-019-1) · [Abbott and Gardner 1967](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/AE504749C4EC2CAAA0AD6561BCA7E22A/S0008439500067138a.pdf/an-extremal-problem-in-number-theory.pdf)

Erdős's 1973 survey records Abbott's objection to the ordinary sunflower route as then presented. Its display (4.3) poses the exponential bound for the strong variant with `Ω(a) = k` and quotients coprime to the common gcd, and §4 records the factorial bound `c_r^k k!`. Cong opened Formal Conjectures PR #2199 to formalize the statements. On 13 February 2026 Moritz Firsching reported AlphaProof's powers-of-two disproofs of the exponential and factorial drafts in the PR review, and Cong posted a powers-of-two counterexample to counting distinct prime factors later that day. Cong identified the historical multiplicity formulation on 16 April. For the strong lower bound, squarefree prime labeling gives `H_r(k) ≥ S_r(k)` and hence a lower root bound of `b_r`. [Erdős 1973, §4](https://users.renyi.hu/~p_erdos/1973-21.pdf#page=7) · [Cong's counterexample](https://www.erdosproblems.com/forum/thread/535#post-4279) · [Cong's correction](https://www.erdosproblems.com/forum/thread/535#post-5467) · [Formal Conjectures PR #2199](https://github.com/google-deepmind/formal-conjectures/pull/2199) · [Firsching's review](https://github.com/google-deepmind/formal-conjectures/pull/2199/files)

McKenna (2005) gives a related factorial bound `k!(r−1)^k` for families of divisors of a fixed integer of rank `Ω = k` avoiding ordinary equal gcds. Sunder, Kumrawat and Cheri's note, revised 28 April 2026, uses the prime-power layer identity, padding and Erdős's small- and large-prime split to obtain `exp((log(r−1)+o(1)) log N/log log N) ≤ f_r(N) ≤ exp(O_r(log N · log log log N/log log N))`. Nat Sothanaphan pointed to Bell, Chueluecha and Warnke (2021) for the uniform set bound, and the revision cites its Theorem 1. On 29 April 2026 Bloom credited the split to Erdős and pointed to the existing implication from a fixed-base sunflower bound to the conjectured scale. [McKenna 2005](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v12i1r66/pdf) · [Sunder, Kumrawat and Cheri, revised note](https://hrishis18.github.io/gcd-sunflower-paper/gcd_sunflower_obstruction.pdf?v=20260428) · [Bell, Chueluecha and Warnke](https://arxiv.org/abs/2009.09327) · [Sothanaphan's citation correction](https://www.erdosproblems.com/forum/thread/535#post-5987) · [Sunder's revision post](https://www.erdosproblems.com/forum/thread/535#post-6013) · [Bloom on the split](https://www.erdosproblems.com/forum/thread/535#post-6020) · [Bloom on the implication](https://www.erdosproblems.com/forum/thread/535#post-6021)

Bloom credits Alweiss, Lovett, Wu and Zhang's sunflower bounds in Erdős's argument for the earlier subpower estimate. The April revision uses the sharper uniform bound of Bell, Chueluecha and Warnke. [Bloom's indexed catalog](https://www.erdosproblems.com/search_bib/Er73/open) · [Alweiss, Lovett, Wu and Zhang](https://arxiv.org/abs/1908.08483)

Erdős already observed in 1964, p. 644, that the root of the at-most-width sunflower forcing threshold has a limit, and left its finiteness open. Padding identifies that threshold with `S_r(k) + 1`, whose roots have the same limit as those of `S_r(k)`. OpenAI's unrefereed preprint *An exponential bound for sunflowers* (24 November 2026) gives a quantitative bound for families of distinct sets of size at most `k` and derives `b_r = lim_{k → ∞} S_r(k)^{1/k}` using Abbott's product construction and Fekete's lemma. Its accompanying Lean theorem gives the existence of a uniform base for sets of size exactly `k`, which supplies the sunflower bound for the arithmetic proofs. OpenAI attributes the manuscript and supporting proof artifacts to an unnamed internal model. [Erdős 1964, p. 644](https://users.renyi.hu/~p_erdos/1964-10.pdf#page=1) · [OpenAI preprint source, root-growth argument](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-exponential-bound-for-sunflowers-November-24-2026/build/recurrence.tex#L288-L303) · [Preprint](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf) · [Lean theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Sunflower/FixedBase.lean#L38-L45) · [Upstream attribution](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/README.md)

Patrick White's AI-generated Erdős Problem a Day report of 12 August 2026 gives a table of reported exact values of `f_3(N)` through `N = 125`. Arhan Canli reports exact values and optimal sets for `1 ≤ N ≤ 64`, with separate computational checks documented in the repository. [Erdős Problem a Day report](https://erdosproblemaday.com/report/535) · [Canli's computations](https://github.com/arhancanli/quantavane-erdos-results/blob/061fd875ec8de8ed7f7f6f58a11905b3a0f9f622/535/README.md)

Lynn Hughes's public Lean file, committed on 25 November 2026 at 07:49 UTC and listed by Erdős Problem a Day that day, proves the catalog bound `erdos_535` from OpenAI's sunflower theorem. [Hughes's Lean file](https://github.com/LynnAnalytics/math/blob/1d3535fbab74f4366d876be1ef9bb9f937207558/erdos535.lean) · [Erdős Problem a Day listing](https://erdosproblemaday.com/problem/535)

Kenta Kitamura's public Lean formalization proves the two existential upper bounds selected here, `erdos_535` and `erdos_535.variants.sunflower_strong`, plus the Formal Conjectures specialization `erdos_535.variants.first_open_case` for `r = 3`. GitHub records the initial public commit on 26 November 2026 at 00:23:05 UTC and the first proof commit at 00:29:35 UTC, pushed at 00:29:37 UTC. Papex dates its listing of the work to 26 November. Both developments use OpenAI's fixed-base sunflower theorem and the small-prime/prime-power-layer reduction for the catalog bound. Kitamura groups large-prime layers by width. His strong proof adds a second copy of every layer tagged by the prime's full valuation to get a bound with base `C_r²` from a uniform sunflower base `C_r`. This is related to the one-tag-per-prime construction in `Strong.lean`. The selected strong proof here uses weighted prime supports and disjoint-prime amplification. [GitHub activity](https://github.com/KitaKen1/erdos535-equal-pairwise-gcds/activity) · [Initial commit](https://github.com/KitaKen1/erdos535-equal-pairwise-gcds/commit/02031081f4d59e9a487eb60629f8b22073483068) · [First proof commit](https://github.com/KitaKen1/erdos535-equal-pairwise-gcds/commit/962e156cca56704950f55323579858a332c142f2) · [Pinned Lean assembly](https://github.com/KitaKen1/erdos535-equal-pairwise-gcds/blob/962e156cca56704950f55323579858a332c142f2/lean/Erdos535.lean) · [Tagged-layer proof](https://github.com/KitaKen1/erdos535-equal-pairwise-gcds/blob/962e156cca56704950f55323579858a332c142f2/lean/Erdos535/Strong.lean) · [Papex listing](https://papex.org/problems/erdos-problem-535)

To our knowledge, the two sharp arithmetic limits and the explicit bound `H_r(k) ≤ (1 + b_r)^k` for every `k` are new. The "to our knowledge" novelty claim reflects a targeted search on 27 November 2026 of public web and literature indexes and indexed GitHub sources for “Erdős Problem 535”, “equal pairwise gcd”, “normalized logarithmic limit”, “sunflower root growth” and “strong optimal base”. The search also checked Formal Conjectures, Papex, Kitamura's repository, the OpenAI release and erdosproblems.ai, Plasma AI's wiki. Bloom's indexed catalog and source data record the open label and nine comments. An anonymous read of the live proof-claims tab on 27 November showed zero submissions there. The search covers public, indexed material and readable repository trees. [Catalog data](https://github.com/teorth/erdosproblems/blob/3d8f9124f4cf41231d9ca0e163960bba17dc044b/data/problems.yaml#L9843-L9859) · [Indexed discussion](https://www.erdosproblems.com/forum/thread/535) · [erdosproblems.ai](https://erdosproblems.ai/wiki/problems/integer_sequences/E0535) · [Proof claims tab](https://www.erdosproblems.com/forum/thread/535/proof-claims)

Formal Conjectures also states the solved bounds of Erdős and of Abbott and Hanson. Its `erdos_535.variants.first_open_case` follows from `erdos_535` at `r = 3`. [Pinned Formal Conjectures statements](https://github.com/google-deepmind/formal-conjectures/blob/6fbb54f24ccc2e64dcfaffc28c58950e377110d2/FormalConjectures/ErdosProblems/535.lean)

## Publication layout

`Challenge.lean` states the results using only Mathlib imports. Its five `sorry` proofs are deliberate: this file contains the statements to audit. `NoConstantPairwiseGcdCoprimeSubsets`, `AllBigOmega` and `f`, and the statements of `erdos_535` and `erdos_535.variants.sunflower_strong`, are copied verbatim from `formal-conjectures` (commit `6fbb54f24c`), apart from their category attributes. [Pinned Formal Conjectures statements](https://github.com/google-deepmind/formal-conjectures/blob/6fbb54f24ccc2e64dcfaffc28c58950e377110d2/FormalConjectures/ErdosProblems/535.lean)

- `optimalBase r` is `b_r`, the supremum of `F.card ^ (1 / m)` over `r`-sunflower-free families `F` of `m`-element sets of natural numbers (`baseCandidates`, `Uniform`, `SunflowerFree`).
- `normalizedLog r N` is `log f_r(N) · log log N / log N`.
- `strongExtremal r k` is `H_r(k)`.

The `Erdos535` namespace contains the five compared theorems.

- `erdos_535`, the upper bound of `formal-conjectures`.
- `erdos_535_sharp`, the limit of `normalizedLog r`.
- `erdos_535.variants.sunflower_strong`, the existential strong bound of `formal-conjectures`.
- `erdos_535_strong_sharp`, the limit of `strongExtremal r k ^ (1 / k)`.
- `erdos_535_strong_explicit`, the optimal bound `(strongExtremal r k : ℝ) ≤ (1 + optimalBase r) ^ k` for every `k`.

`Solution.lean` imports the proof development and supplies the five theorems. `comparator.json` selects their names and the allowed axioms for [Comparator](https://github.com/leanprover/comparator).

The proof development lives under `Erdos535/`:

- `Statement.lean` repeats the `formal-conjectures` definitions of `Challenge.lean`. `OptimalBase.lean`, `SharpUpper.lean` and `StrongSharp.lean` define `optimalBase`, `normalizedLog` and `strongExtremal`, which `Challenge.lean` repeats.
- `Layers.lean` defines the prime-power layers of an integer, and `Padding.lean` and `OptimalPadding.lean` pad set families to a common size.
- `FiniteBound.lean`, `Cutoff.lean` and `UpperAsymptotic.lean` prove the small-prime cutoff bound, and `Transfer.lean` and `SharpUpper.lean` turn a sunflower bound into the upper bounds for `f_r(N)`.
- `Lower.lean` and `Lower/` prove the product construction and the lower bound for `f_r(N)`, and `SharpLimit.lean` the first limit.
- `Strong.lean`, `StrongWeights.lean`, `StrongWeighted.lean`, `StrongProduct.lean` and `StrongSharp.lean` prove the upper bound for the strong variant. `CompositionCount.lean`, `StrongLower.lean`, `StrongLowerAnalysis.lean` and `StrongLowerEnvelope.lean` prove its lower bound, and `StrongLimit.lean` the second limit.
- `FinalAssembly.lean` supplies the sunflower bound from OpenAI's theorem and assembles the five compared theorems.

Three vendored libraries live under `vendor/`, each under its own directory with its upstream license and a provenance README:

- `vendor/OAI/` holds the 7,272 OpenAI modules in the import closure of `OAI.Combinatorics.Sunflower.FixedBase`, from `openai/math` at commit `3344da59991ed94f9ba711217b29c1d760badfa6`, under Apache-2.0. They are ported to Lean v4.35.0 under their upstream module names. Two of their proofs differ from upstream so that each kernel Comparator runs can check them. The provenance README records these proofs and every port edit. [Upstream source](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI)
- `vendor/Lemmata/` holds 37 unchanged modules from `ZIB-IOL/lemmata` at commit `a2dd430f283febd755a6ee6932d0b0fdabfb330c`, the revision pinned by OpenAI. They accompany Kirill Khoruzhii's *Crossing Decomposition for Subquadratic Noncommutative Circuits* under CC BY 4.0, and their Matrix directory keeps the upstream Apache-2.0 notice for its adapted sources. [Upstream source](https://github.com/ZIB-IOL/lemmata/tree/a2dd430f283febd755a6ee6932d0b0fdabfb330c)
- `vendor/FixedPointTheorems/` holds 5 modules from harfe's `fixed-point-theorems-lean4` at commit `770940ddf9878cf61952ed53d910b92bca841838`, the revision pinned by OpenAI, under MIT. They include OpenAI's Lean compatibility patch, which is under Apache-2.0. [Upstream source](https://github.com/harfe/fixed-point-theorems-lean4/tree/770940ddf9878cf61952ed53d910b92bca841838)

`blueprint/port-manifest.tsv` lists the 7,314 vendored Lean files with the upstream repository, commit, path and Git blob ID of each, alongside its release path and blob ID.

`blueprint/proof.md` describes the arithmetic transfers in prose and names the Lean declarations for each step. The Lean development is the proof of record.

Every Lean file uses the module system: it begins with `module` and exposes its definitions with `@[expose] public section`. `Challenge.lean`, `Solution.lean`, the files under `Erdos535/` and the vendored Lemmata and FixedPointTheorems files import only with `public import`. `vendor/OAI/README.md` records the import exceptions in the OpenAI files. No file outside `vendor/OAI/` imports all of Mathlib. 520 of the OpenAI modules keep upstream's import of all of Mathlib.

`formalization.yaml` records the mathematical sources, authorship, AI use, source fidelity, and review status for a registry submission.

`scripts/StatementCheck.lean` proves that, for every `r ≥ 3`, the attainable bases are bounded above, so `optimalBase r` is a real supremum and not Mathlib's value for an unbounded set. It also proves that `optimalBase r` is at least `2` and is the least base valid for every `r`-sunflower-free uniform family over any ground type, and that the supremum defining `strongExtremal r k` is attained. Run it on a built library with `lake env lean scripts/StatementCheck.lean`. `scripts/` also holds `check-lean-sources.py`, `validate-formalization.rb`, and `verify-comparator.sh` from [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate), unchanged.

The Lean and Mathlib versions are fixed by `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The full build includes `Challenge` and therefore reports its five intentional `sorry` warnings. The vendored libraries also report upstream linter and deprecation warnings. The proofs in `Solution` can also be built directly with `lake build Solution`.

## Citation

```bibtex
@misc{PlasmaAI:erdos-535,
  author = {{Plasma AI}},
  title = {{Erdős Problem 535: sets without r equal pairwise gcds}},
  howpublished = {\url{https://github.com/plasma-ai/erdos-535}},
  year = {2026}
}
```
