# FixedPointTheorems source provenance

These five Lean modules are the import closure of `FixedPointTheorems.brouwer`
from [harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4/tree/770940ddf9878cf61952ed53d910b92bca841838)
at commit `770940ddf9878cf61952ed53d910b92bca841838`. They are distributed under
the [MIT license](LICENSE), copyright 2026 harfe.

Harfe's proof of Brouwer uses the cubical Sperner lemma. The upstream
`cubical_sperner_prep.lean` credits H. W. Kuhn's 1960 paper for its approach.
[Upstream source and attribution](https://github.com/harfe/fixed-point-theorems-lean4/blob/770940ddf9878cf61952ed53d910b92bca841838/FixedPointTheorems/cubical_sperner_prep.lean#L8-L11)
· [Some Combinatorial Lemmas in Topology](https://doi.org/10.1147/rd.45.0518)

- `FixedPointTheorems/apply_cubical_sperner.lean`
- `FixedPointTheorems/brouwer.lean`
- `FixedPointTheorems/convex_homeos.lean`
- `FixedPointTheorems/cubical_sperner.lean`
- `FixedPointTheorems/cubical_sperner_prep.lean`

`OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Convex.FixedPoint`
uses the Brouwer theorem.
They incorporate the source hunks of the [OpenAI compatibility patch](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/patches/fixed-point-theorems-lean4341.patch)
from `openai/math` at commit `3344da59991ed94f9ba711217b29c1d760badfa6`,
distributed under the [Apache License 2.0](../OAI/LICENSE). The release uses
the Lean module system and replaces the patch's umbrella `import Mathlib`
with explicit imports. For Lean v4.35.0, the release also supplies the
dimension equality to both rewrites in `child_map_inj`.
[Port manifest](../../blueprint/port-manifest.tsv)
