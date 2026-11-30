# Lemmata source provenance

These modules come from the `lean/` directory of [ZIB-IOL/lemmata](https://github.com/ZIB-IOL/lemmata/tree/a2dd430f283febd755a6ee6932d0b0fdabfb330c) at commit `a2dd430f283febd755a6ee6932d0b0fdabfb330c`, the revision pinned by OpenAI's formalization.

The source accompanies Kirill Khoruzhii's *Crossing Decomposition for Subquadratic Noncommutative Circuits*. Lemmata publishes each entry, prose and Lean alike, under the Creative Commons Attribution 4.0 International license (CC BY 4.0) unless the entry names another license, and this entry names none. The upstream repository has no license file of its own, so `LICENSE` in this directory holds the CC BY 4.0 legal code. [Entry](https://lemmata.iol.berlin/crossing-decomposition) · [Upstream license terms](https://github.com/ZIB-IOL/lemmata/blob/a2dd430f283febd755a6ee6932d0b0fdabfb330c/docs/about.md) · [License](LICENSE)

The Matrix directory retains the upstream [provenance notice](Lemmata/FockCircuits/Matrix/NOTICE.md) and [Apache 2.0 license](Lemmata/FockCircuits/Matrix/Apache-2.0.txt) for the adapted matrix sources.

The files below form the import closure of the six Lemmata modules used by the vendored OpenAI code. They are unchanged copies of the upstream files, which already target Lean and Mathlib v4.35.0. The [port manifest](../../blueprint/port-manifest.tsv) gives the upstream and vendored Git blob ID of each file.

- `Lemmata/FockCircuits/Asymptotics.lean`
- `Lemmata/FockCircuits/BasisAction.lean`
- `Lemmata/FockCircuits/Circuit.lean`
- `Lemmata/FockCircuits/Compiler.lean`
- `Lemmata/FockCircuits/CrossingCircuit.lean`
- `Lemmata/FockCircuits/Duality.lean`
- `Lemmata/FockCircuits/EnergyProjection.lean`
- `Lemmata/FockCircuits/Exterior.lean`
- `Lemmata/FockCircuits/ExteriorMatching.lean`
- `Lemmata/FockCircuits/Families.lean`
- `Lemmata/FockCircuits/FiniteIdentity.lean`
- `Lemmata/FockCircuits/FiniteShearCircuit.lean`
- `Lemmata/FockCircuits/Kernel.lean`
- `Lemmata/FockCircuits/KernelCoevaluation.lean`
- `Lemmata/FockCircuits/KernelOperators.lean`
- `Lemmata/FockCircuits/KernelOrientation.lean`
- `Lemmata/FockCircuits/KernelRectangle.lean`
- `Lemmata/FockCircuits/KernelScaling.lean`
- `Lemmata/FockCircuits/Laplace.lean`
- `Lemmata/FockCircuits/LaurentExterior.lean`
- `Lemmata/FockCircuits/MarkedIdentity.lean`
- `Lemmata/FockCircuits/Matching.lean`
- `Lemmata/FockCircuits/MatchingResidue.lean`
- `Lemmata/FockCircuits/Matrix/CircuitBuilders.lean`
- `Lemmata/FockCircuits/Modes.lean`
- `Lemmata/FockCircuits/NormalSymbol.lean`
- `Lemmata/FockCircuits/OperatorMatrix.lean`
- `Lemmata/FockCircuits/PartialCancellation.lean`
- `Lemmata/FockCircuits/Partition.lean`
- `Lemmata/FockCircuits/PartitionAnalysis.lean`
- `Lemmata/FockCircuits/Pascal.lean`
- `Lemmata/FockCircuits/PascalShears.lean`
- `Lemmata/FockCircuits/Shear.lean`
- `Lemmata/FockCircuits/SignedKernel.lean`
- `Lemmata/FockCircuits/SparseCircuit.lean`
- `Lemmata/FockCircuits/StateIdentity.lean`
- `Lemmata/FockCircuits/Wick.lean`
