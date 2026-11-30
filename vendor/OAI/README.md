# OAI source provenance

This directory contains the 7,272 OpenAI Lean modules in the transitive import
closure of `OAI.Combinatorics.Sunflower.FixedBase`. The files retain their paths
under upstream `lean/` at commit `3344da59991ed94f9ba711217b29c1d760badfa6`.
Upstream attributes the proofs to an internal OpenAI model. OpenAI distributes
the code under the Apache License 2.0. `LICENSE` is a copy of upstream's
`lean/LICENSE`, which contains the Apache copyright template, and the source
files carry no named copyright notice.
[Upstream source](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean)
· [Upstream attribution](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/README.md)
· [Apache License 2.0](LICENSE) · [File inventory](FILES.txt)

| Module prefix | Files |
| --- | ---: |
| `OAI.Analysis.AffineBernstein` | 1 |
| `OAI.Combinatorics.Sunflower` | 31 |
| `OAI.Computability.BinPacking` | 46 |
| `OAI.Computability.BorderVNP` | 5,284 |
| `OAI.Computability.FiniteCompiler` | 9 |
| `OAI.Computability.QuantumFactoring` | 78 |
| `OAI.Computability.RationalHitting` | 46 |
| `OAI.Computability.VPVNP` | 506 |
| `OAI.Geometry.HyperbolicGroups` | 395 |
| `OAI.Geometry.IntegralFillings` | 1 |
| `OAI.LinearAlgebra.MatrixMultiplication` | 32 |
| `OAI.LinearAlgebra.SpectralBooks` | 806 |
| `OAI.Probability.Perceptron` | 36 |
| `OAI.Probability.SpanningForest` | 1 |

`FixedBase.lean` proves `OAI.Combinatorics.Sunflower.erdosRadoSunflower`. For
each `r ≥ 3`, there is a natural base `C` such that any finite family of more
than `C ^ k` distinct `k`-element sets contains an `r`-sunflower.
[Upstream theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Sunflower/FixedBase.lean)

Each module is marked as modified and uses `module`, `public import`, and
`@[expose] public section` for the Lean module system. This exposes definition
bodies to importing modules. The `OAI` Lake library enables
`backward.privateInPublic`, which also exports private declaration information
under the existing private names and allows name resolution to use it. The
source retains the `private` modifiers, and `backward.privateInPublic.warn` is
disabled for `OAI`. Modules using `open private` explicitly import
`Batteries.Tactic.OpenPrivate`. The port also adapts syntax and Mathlib API
calls for Lean and Mathlib v4.35.0. The closure uses Lean, Mathlib, Batteries,
`FixedPointTheorems.brouwer`, and `Lemmata.FockCircuits`. The upstream source
targets Lean v4.34.1.
[Lean v4.35.0 name resolution](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/ResolveName.lean#L105-L123)
· [Lean v4.35.0 declaration export](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/AddDecl.lean#L110-L143)

The [port manifest](../../blueprint/port-manifest.tsv) lists all 7,314 vendored
Lean files in path order, including the separate FixedPointTheorems and
Lemmata sources. Each row identifies the upstream GitHub repository, commit,
path and Git blob ID alongside the release path and blob ID. To reproduce a
row, read the upstream ID with `git rev-parse <upstream_commit>:<upstream_path>`
in the upstream checkout and the release ID with
`git hash-object --no-filters -- <vendor_path>` in this checkout.

## Lean v4.35.0 port edits

- Added the module header, modification notice, public imports and exposed
  section to every OpenAI module. Added `Batteries.Tactic.OpenPrivate` to the
  594 modules that use `open private`.
- Escaped the new keyword `given` in `BinPacking.Games.Reindexing` and in
  `BorderVNP.DiagonalCalendarPlannerCandidateSites`,
  `BorderVNP.DiagonalPretypedFundedInputs` and `BorderVNP.GeometryAdviceStripe`.

The table gives the remaining edits. Paths are module names relative to `OAI`.

| Module | Edit |
| --- | --- |
| `Combinatorics.Sunflower.BroadcastCode` | Import `Mathlib.Algebra.Order.BigOperators.Group.Finset` for `Finset.sum_le_sum`. |
| `Computability.BinPacking.PCP.PreprocessingMachineBounds` | Apply `Fin.val` to `rowIndex_rotation` before rewriting in `reverseIndex_internal`, so the dependent vector index retains its bound proof. |
| `Computability.BorderVNP.BranchCurveGeometric` | Expose the ring-homomorphism application and use the polynomial evaluation equations explicitly to simplify the constant term. |
| `Computability.BorderVNP.BranchCurveSeparable` | Use the renamed `motive` argument of `IntermediateField.adjoin_induction`. |
| `Computability.BorderVNP.CellGadgetRowCost` | In `meter_scopedFlags`, replace each `unfold scopedGlue; omega` step with a rewrite by a local equation for `scopedGlue` and explicit `Nat.add_le_add` and `Nat.le_add` lemmas. The equation writes `layoutSize (.lit 0)`, the length of a list with 137,770 entries, as a function applied to the variable `x`. This stops kernels from evaluating that length and preserves the theorem statement. |
| `Computability.BorderVNP.CellLocalBlockCost` | In `blockPrinter_meter`, prove the unscaled header inequality with `omega` and lift it with `Nat.mul_le_mul_left`. This keeps the factor `10^19` out of the arithmetic proof and preserves the theorem statement. |
| `Computability.BorderVNP.CubeHostScatterRows` | Use the finite-type decidability instance directly for `KeepsDirectory`. |
| `Computability.BorderVNP.DecisionDeformationCuts` | Import `Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian` for finiteness of minimal primes. |
| `Computability.BorderVNP.DiagonalCalendarMeasuredFundedIssue` | Import all of `DiagonalCalendarMeasuredOwnedColumn` and read its auxiliary proof body with `withoutExporting` inside `receiverOf`. |
| `Computability.BorderVNP.DiagonalCalendarSiteOnStoredOriginalReports` | Mark `receivedStoredNative` as `meta` for the term elaborator. |
| `Computability.BorderVNP.DiagonalCalendarStoredReportPoint` | Expose the generated `StoredReportPointOnOriginalInputs` type so the witness elaborator can reduce it to a dependent pair. |
| `Computability.BorderVNP.DiagonalHostHeaderAtFrameTerm` | Mark `startupHeader` as `meta` for its two term elaborators. |
| `Computability.BorderVNP.DiagonalOriginalFundedInputTerm` | Mark `operandFields`, `findField`, `copy`, `beforeSum`, `fromEvidence` and `fill` as `meta` for `originalFundedInputs%`. |
| `Computability.BorderVNP.DiagonalOriginalStoredPacketValue` | Mark `originalStoredPacketValue` as `meta` and add a meta import of `DiagonalOriginalStoredSiteIndices` for its helper. |
| `Computability.BorderVNP.DiagonalOriginalStoredReportShape` | Mark `storedReportAtOriginalSite` as `meta` for the term elaborator. |
| `Computability.BorderVNP.DiagonalOuterPowerRead` | State the epoch equality and the type of the transported power-input family explicitly in `advancePowerInput`. |
| `Computability.BorderVNP.DiagonalPretypedFundedInputs` | Mark `physicalInputs` as `meta` for `originalFundedTypedInputs%`. |
| `Computability.BorderVNP.DiagonalReindexedOpeningWriter` | Mark `nativeSlotParameters` as `meta` for `writerAcrossCables%`. |
| `Computability.BorderVNP.DiagonalReportedEndAddressTerm` | Mark `reportedEndAddressOperands` as `meta` for the term elaborator. |
| `Computability.BorderVNP.DiagonalReturnedWriterEligibilityTerm` | Mark `fromRegisteredEligibility` as `meta` for the term elaborator. |
| `Computability.BorderVNP.DiagonalSelectedCalendarObservation` | Mark `storedLookupTerm` as `meta` for the term elaborator. |
| `Computability.BorderVNP.DiagonalSelectedCalendarPaidEmissionTerm` | Mark `argumentNames`, `emissionAtRecordedCalendar`, `routeAtRecordedCalendar` and `markedEmissionAtReturn` as `meta` for the term elaborator. |
| `Computability.BorderVNP.DiagonalStageSavedTags` | Declare the `ReplayInput` result as `Type` so Lean can elaborate the tactic block that supplies it. |
| `Computability.BorderVNP.FiniteEvaluatorReportFactors` | Lift the tape equality through the bounded row read before applying `matrixEquiv_read`. |
| `Computability.BorderVNP.FiniteEvaluatorReportMatrices` | Lift the recovered tape equality through the bounded row read before applying `matrixEquiv_read`. |
| `Computability.BorderVNP.HittingSetHybrid` | Import `Mathlib.Algebra.MvPolynomial.Degrees` for `degreeOf` and `monomial_le_degreeOf`. |
| `Computability.BorderVNP.ParseBooleanPhysical` | Remove the trailing `rfl` in `weightEdge_dst`, which `simp` now closes. |
| `Computability.BorderVNP.TeamPublicWords` | Use `simpa … using!` to compare the expanded program terms. |
| `Computability.QuantumFactoring.AIGDivisionBounds` | Import all of `Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.Udiv` for unfolding the division circuit. |
| `Computability.QuantumFactoring.BitStackListIndex` | Remove the reflexive `congrFun` cast from `step`. The typed cast to `dropStep` remains. |
| `Computability.RationalHitting.Certificates` | Name the map argument `g := j` to `IsLocalization.lift`. |
| `Computability.RationalHitting.DenseDeterminant` | Apply the exported `stepEntry_eq` equation pointwise to finish the proof of `denseStep`. |
| `Computability.RationalHitting.Determinant` | Rewrite with `birdDetSpec_zero` and `stepEntry_eq` to use the exported determinant specification equations. |
| `Computability.RationalHitting.RationalBinary` | Use the finite register's stored bound for the value of its image under `reduceReg`. |
| `Computability.VPVNP.Barycenter` | Import `Mathlib.Algebra.BigOperators.Ring.Finset` for finite sums. |
| `Computability.VPVNP.RAMSortRouting` | Import `Mathlib.Data.LawfulXor.Basic` and use `xor_cancel_right` in `partner_partner`. |
| `Computability.VPVNP.RAMTapeWordSimple` | Import all of `Init.Data.Nat.Bitwise.Basic` to expose the bitwise operators for the existing scan proof. |
| `Computability.VPVNP.SpanningStar` | Import `Mathlib.Algebra.BigOperators.Field` for finite-sum division. |
| `Geometry.HyperbolicGroups.ConditionalStar` | Whitespace adjustment in the proof source. |
| `Geometry.HyperbolicGroups.FinitePolyhedronPathAlgebra` | Convert between a path quotient and Mathlib's `End`-wrapped fundamental group using `fromPath` and `toPath`. Reduce equality of group elements to path equality using `End.ext`. |
| `Geometry.HyperbolicGroups.HSpaceFundamental` | Use the same conversions for `combine` and destruct the `End` and quotient wrappers in the unit and interchange proofs. |
| `Geometry.HyperbolicGroups.HSpacePathObstruction` | Wrap loop and difference classes with `fromPath` and use `toPath` and `End.ext` in the path identities. |
| `Geometry.HyperbolicGroups.IndexedFillingValue` | Convert group elements at the path representatives, monodromy, path-lifting and simple-connectivity proof boundaries. |
| `Geometry.HyperbolicGroups.LoopSpaceReversal` | Lift the quotient equality through `FundamentalGroup.fromPath`. |
| `Geometry.HyperbolicGroups.VoltageEdgeCorrection` | Choose a representative of the underlying path quotient and lift its equality through `FundamentalGroup.fromPath`. |
| `LinearAlgebra.SpectralBooks.EnergyPartition` | Import `Mathlib.MeasureTheory.Integral.IntegralEqImproper` for the rescaling of the improper integral. |
| `LinearAlgebra.SpectralBooks.Exterior.Signs` | Import `Mathlib.Data.Finset.Basic` for the finset filter, insert and erase identities. |
| `LinearAlgebra.SpectralBooks.IntervalMoments` | Import `Mathlib.Analysis.Analytic.Uniqueness` for equality of analytic functions that agree locally. |
| `LinearAlgebra.SpectralBooks.ProgramCode.SignedProgramDecoding` | Simplify the failed parser results in invalid tag cases using the exported `StateT.run_failure` lemma. |
| `LinearAlgebra.SpectralBooks.RationalDerivative` | Specify the ring-homomorphism and square-zero-extension projection simp lemmas in the addition and subtraction proofs. |
| `LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramOrder` | Show that the bounded index equals the input index in the zero case of `slotAt_eq` by `Fin.ext` and `Nat.min_eq_right`. |
| `LinearAlgebra.SpectralBooks.SignedWitness` | Import `Batteries.Control.Lemmas` for `StateT.run_failure` in the option parser proof. |
| `LinearAlgebra.SpectralBooks.SpineBall` | Import `Mathlib.Probability.Distributions.Gaussian.Fernique` for Gaussian integrability. |

### Generated declarations and verification

A line-based source scan found 284 `elab` or `elab_rules` declarations, eight
`run_cmd` sites, 14 `addDecl` calls, 750 `open private` lines in 594 files, and
158 `quotPrecheck` settings. The elaborators and commands run during Lean's
build. The table gives the declarations installed by `addDecl`. Module names
and the two qualified declaration names are relative to
`OAI.Computability.BorderVNP`. The remaining declaration names are relative
to `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt`.

| Module | Generated declarations |
| --- | --- |
| `DiagonalCalendarClockFromOriginalRequests` | `clockFromOriginalRequests` |
| `DiagonalCalendarEarnedOriginalReportPoints` | `existsStoredPointOnOriginalReports` |
| `DiagonalCalendarMarkersOnOriginalReports` | `OriginalReportedMarkerStatement`, `fundedMarkersOnOriginalReports` |
| `DiagonalCalendarNativeNextSelection` | `MeasuredNativeNextSelection`, `frozenNativeNext_selection` |
| `DiagonalCalendarOriginalReportFundingAtMarker` | `OriginalMarkerFundingStatement`, `fundedReadAtOriginalReportMarker` |
| `DiagonalCalendarOriginalReportObservation` | `OriginalReportObservation`, `frozenOriginalReportObservation` |
| `DiagonalCalendarRegistrationsFromReportedRosters` | `originalRegistrationsFromReportedRosters` |
| `DiagonalCalendarStoredReportPoint` | `StoredReportPointOnOriginalInputs`, `storedReportsFromOriginalPoints` |
| `DiagonalOriginalReportedOwners` | `RoutingISA.Evaluator.SignedPrep.ReturnedCandidateReports.ownersOnOriginalReturn` |
| `DiagonalRegisteredDeclaredOwnerRead` | `TeamContraction.PreparationFrame.SelectedLookupSites.publishedOwnerOnDeclaredCell` |

The port passes `forceExpose := true` only for the four generated proposition
abbreviations and `StoredReportPointOnOriginalInputs`. This lets importers
unfold those definitions in the existing applications.
`DiagonalCalendarMeasuredFundedIssue` uses `import all` and scopes
`withoutExporting` to the existing auxiliary proof-body lookup.

The source comparison against the pinned blobs checks that the generators
retain their declaration type and value expressions across the module,
visibility and metaprogram phase changes. This is a comparison of source
expressions. Equality of the elaborated environments across Lean and Mathlib
versions remains unverified.

### Proofs changed for the independent kernels

Two proofs differ from upstream so that each kernel Comparator runs can check
them. The port table gives both edits. Upstream, `blockPrinter_meter` in
`CellLocalBlockCost` scales an `omega` step by `10^19`, and
`meter_scopedFlags` in `CellGadgetRowCost` unfolds the closed constant
`scopedGlue`. Lean4Lean, NanoDa, con-leche and con-ron exceed their recursion,
stack or fuel limits on these steps. The checkers reduce a closed sum of
natural numbers to one numeral, which for `scopedGlue` means computing
`layoutSize (.lit 0)`, the length of a list with 137,770 entries. The
replacement proofs keep the factor `10^19` out of `omega` and keep
`layoutSize (.lit 0)` next to a variable. Both theorem statements are
unchanged.

<details>
<summary>Compile-time helpers marked <code>meta</code> in 91 BorderVNP modules</summary>

Lean v4.35.0 requires elab commands to call metaprogram definitions marked
`meta`. Each definition below is used by an elaborator or by its helper code.
The edits add the phase modifier and preserve the declaration body.

| Module relative to `OAI.Computability.BorderVNP` | Definitions |
| --- | --- |
| `CellCQFPolynomialDegree` | `isC`, `headClock`, `derive` |
| `DiagonalActualNativeSourceIssuanceTerm` | `headed`, `readArguments`, `findArgument`, `atParameter`, `setupWords`, `checkedWord` |
| `DiagonalCalendarAdmittedRegisteredExecution` | `executionOnObservedReports` |
| `DiagonalCalendarBareOwnedHostWords` | `closeHostFamily` |
| `DiagonalCalendarBuilderAtReplay` | `operationAtReturnedLookup` |
| `DiagonalCalendarEarnedOriginalReportPoints` | `originalReportArgument`, `originalFundedImage`, `atOriginalReportEmission`, `originalSourceIntervals`, `originalAndProjection`, `compactOriginalProjections`, `withOriginalSectionBinders`, `closeOriginalStoredBindings` |
| `DiagonalCalendarFrozenRun` | `headerSlot`, `operatorHeaderSlot` |
| `DiagonalCalendarFundedEmissionOnOriginalReports` | `applyReturnedSite` |
| `DiagonalCalendarFundedHostOnOriginalReports` | `originalHostArguments` |
| `DiagonalCalendarFundedOwnerWordsOnOriginalReports` | `reportWitness`, `ownerOperand`, `declaredCellRead` |
| `DiagonalCalendarFundedRegisteredExecution` | `retainedFieldCalls`, `realProgram` |
| `DiagonalCalendarFundedRoster` | `namedArguments`, `asApplication`, `frozenRosterProof` |
| `DiagonalCalendarFundedSourceChart` | `applied`, `chartAtIssuedControl` |
| `DiagonalCalendarGuardedRegisteredPacket` | `receiptHead`, `candidateParameters`, `originalInputs`, `registeredPacket` |
| `DiagonalCalendarIssuedNativeGuess` | `originalGuessSelection` |
| `DiagonalCalendarIssuedObservedAt` | `observationOnSelectedRoutes` |
| `DiagonalCalendarIssuedRowEmission` | `restoredReportApplication` |
| `DiagonalCalendarIssuingRoutes` | `appliedAt`, `parametersOf` |
| `DiagonalCalendarLookupArgumentEmission` | `slotReceiptArguments` |
| `DiagonalCalendarLookupBundleDelivery` | `selectedOwnerProof`, `recordedOwnerEquality`, `atRecordedReportOwner`, `fourPacketFields`, `atPointwiseOriginalPackets`, `reportParameter`, `receivedOriginalAt`, `reportRuleAt` |
| `DiagonalCalendarLookupFragmentGeometry` | `makeRecordedGeometry` |
| `DiagonalCalendarLookupOwnerReadback` | `calendarLookupOwnerRead` |
| `DiagonalCalendarLookupSignedWords` | `atHead`, `plannerEquality`, `returnedSignedWords` |
| `DiagonalCalendarLookupSourceOwners` | `publishedLookupSource`, `originalLookupSourceOwners` |
| `DiagonalCalendarMixedOnOriginalReports` | `headed`, `number`, `argument`, `project`, `field`, `chosenReport`, `abstractAt`, `letAt`, `atTeam`, `atField`, `compileReport` |
| `DiagonalCalendarNativeOpeningRule` | `openingHead`, `openingWithReturnedProjection`, `actualOpeningImplication`, `ruleAtLookup` |
| `DiagonalCalendarNativeWriterOnOriginal` | `residentWriterTerm` |
| `DiagonalCalendarObservedWriterOnOriginal` | `checkedHistory`, `selectedWriterOnEntries` |
| `DiagonalCalendarOpeningAtOriginalReadback` | `openingBinderNames`, `originalRebankOpeningRule` |
| `DiagonalCalendarOriginalFieldCanonicalEntry` | `parameter`, `argument`, `readerOnHistory`, `entryOnSelectedGeometry` |
| `DiagonalCalendarOriginalFieldReportWords` | `argumentOf`, `originalVisit`, `wordsFollowingWriter`, `reportOnSelectedWriter` |
| `DiagonalCalendarOriginalFieldWriter` | `checkedOperands` |
| `DiagonalCalendarOriginalHostCoordinate` | `originalReturnedHostIdentity` |
| `DiagonalCalendarOriginalHostVisit` | `originalHostVisit` |
| `DiagonalCalendarOriginalReportHostHistory` | `reportAtHistory`, `stageOnOriginal` |
| `DiagonalCalendarOriginalReportOperation` | `recordedNames`, `readNative`, `named`, `payReport`, `onIssuedPoint`, `fundedReportOnField` |
| `DiagonalCalendarOriginalRequestFamily` | `requestsFromReportedRoute` |
| `DiagonalCalendarOriginalSelectionArgument` | `originalInputSpine`, `issuedInputs`, `assignInputs`, `originalInstanceNames`, `originalEnumeration`, `requiredType`, `dynamicInput`, `nativeArgumentFunction`, `selectionArguments`, `originalWindowFamily` |
| `DiagonalCalendarOriginalSelectionWriter` | `sourceInputs`, `sourceInput`, `nextInput`, `writerOnOriginalSites`, `writerForAdmittedInput` |
| `DiagonalCalendarOriginalStoredCoordinateInputs` | `recordedDeclaration`, `coordinateInputs` |
| `DiagonalCalendarOwnedHostWordsType` | `ownedHostWordView`, `ownedHostWordEquation` |
| `DiagonalCalendarPinnedReportCut` | `originalPinnedReportProof` |
| `DiagonalCalendarPlannerReportCoordinates` | `fieldOf`, `right`, `fundedCoordinates` |
| `DiagonalCalendarRecordedEmissionInputs` | `recordedArgument`, `recordedEmission` |
| `DiagonalCalendarReportWordsOnOriginalReports` | `wordsFromOriginalReports` |
| `DiagonalCalendarRosterFromOriginalStoredReports` | `argumentNamed`, `pinOfSuppliedSource`, `nativeNextAtCheckedReports`, `properMeasuredReportReader`, `overOriginalField`, `routeArguments`, `throughStored`, `rosterOfStoredSite`, `registrationRoster` |
| `DiagonalCalendarRosterHostWords` | `registeredRosterReading` |
| `DiagonalCalendarRoutedNominalPost` | `operandsOf`, `postOperand`, `originalCharges`, `nominalPostMap` |
| `DiagonalCalendarRoutedPostClock` | `rosterField`, `clockAtOriginalRoute` |
| `DiagonalCalendarRoutedSourceExterior` | `originalSourceAgreement` |
| `DiagonalCalendarSourceRunsAtCandidates` | `supplyNativeInputs`, `runOnMeasuredCall` |
| `DiagonalCalendarStoredOriginalReportFamily` | `originalStoredFamilyType` |
| `DiagonalCalendarStoredReportFactsAtOriginalInputs` | `equalitySides`, `originalBundleHome`, `originalReportFields`, `onReportedField` |
| `DiagonalCalendarSubstantiatedRegistrations` | `registeredCompletion` |
| `DiagonalCalendarSubstantiatedSources` | `protectedMeasuredCall` |
| `DiagonalCalendarWriterOnOriginalReports` | `writerAtReportedSites` |
| `DiagonalCandidatePlannerReturnTerm` | `expectHead`, `plannerArguments`, `plannerArgument` |
| `DiagonalCandidateReturnedScanTerm` | `returnedScanApplication` |
| `DiagonalCheckedReturnedSitesTerm` | `headed`, `returnedFamilies`, `decoderInputs`, `positional` |
| `DiagonalChosenReportOnOriginalReturn` | `chosenFacts` |
| `DiagonalFrozenReportKTerm` | `instanceSlot`, `reportParams`, `reportArg`, `staticKWithInventory`, `frozenKSpine`, `keepLookupParameters` |
| `DiagonalIssuedHostProgramTerm` | `issuedProgramApplication` |
| `DiagonalIssuedOpenParameters` | `issuedOpenParameter` |
| `DiagonalOriginalCandidateVisitTerm` | `originalInputs` |
| `DiagonalOriginalDispatchReportTerm` | `reportsFromAttainedTeam`, `matchingSpines`, `dispatchMethod`, `dispatchMethods` |
| `DiagonalOriginalFundedReportTerm` | `atHead`, `projection`, `byName`, `chooseSpec`, `matchActual`, `fundedSite`, `argumentName`, `valuesOf`, `requireValue`, `supplyReport`, `originalOperations` |
| `DiagonalOriginalHostDataTerm` | `returnedSlotInventory`, `returnedPacketVolume` |
| `DiagonalOriginalHostLedgerTerm` | `sourceReader` |
| `DiagonalOriginalIssuedGeometryTerm` | `geometryFromReturn` |
| `DiagonalOriginalRegisteredRosterRequest` | `nativeRoster` |
| `DiagonalOriginalReportFrameTerm` | `originalFrameApplication` |
| `DiagonalOriginalReportSpine` | `recordedApplication`, `argumentsThrough`, `calendarOperation`, `originalArgument` |
| `DiagonalOriginalSnapshotPlannerTerm` | `snapshotAtPlanner` |
| `DiagonalPretypedFundedInputs` | `hasIndependentType`, `namePositions`, `recordedInputs` |
| `DiagonalPublishedWriterApplication` | `inputNames`, `operand`, `selectedApplication` |
| `DiagonalReachedReportOpeningTerm` | `physicalHead` |
| `DiagonalRecordedGeometryTerm` | `receiptParameters` |
| `DiagonalRecordedOriginalHostSourceTerm` | `selectedReturn`, `onReturnedTeams` |
| `DiagonalRegisteredDeclaredOwnerRead` | `declaredReadOnSelected` |
| `DiagonalRegisteredNativeGeometryTerms` | `certificateFields` |
| `DiagonalRestoredPublicationState` | `stateIndex`, `restorePublicationOnReturn` |
| `DiagonalReturnedHostDelivery` | `hostAtReturnedEntry` |
| `DiagonalReturnedReportProviderTerm` | `provideReturnedReport` |
| `DiagonalReturnedWriterGuardTerm` | `scanFields`, `writerHead`, `levelPairs` |
| `DiagonalSelectedCandidateFrameTerm` | `frameHead`, `frameHeadPairs`, `frameLevels` |
| `DiagonalSelectedCandidateWriterLabel` | `writerArgument` |
| `DiagonalSelectedCandidateWriterTerm` | `appliedParameters`, `parameter` |
| `DiagonalSelectedHistoryReportBanks` | `lookupAndReport`, `historyReportAt` |
| `DiagonalSelectedLookupHistoryMethods` | `onActualHistory` |
| `DiagonalSelectedOpeningOnHistory` | `openingIndices`, `observedTail` |
| `DiagonalStoredOriginalSourceOperands` | `restoreOriginalSchema` |

</details>

These BorderVNP modules also mark the listed helpers as `meta` and import
the listed dependencies for use by elaborators. The imports preserve
the original proof-stage access to the source declarations.

| Module relative to `OAI.Computability.BorderVNP` | Meta definitions | Meta imports |
| --- | --- | --- |
| `DiagonalCalendarChargeOnOriginalStoredReport` | `payAtOriginalStoredReport` | `DiagonalCalendarCheckedOperation` |
| `DiagonalCalendarExecutionOnStoredOriginalReports` | none | `DiagonalCalendarReportProgramTerm` |
| `DiagonalCalendarFundedHostOnOriginalReports` | none | `DiagonalRecordedApplicationTerm` |
| `DiagonalCalendarHostSetupOnOriginalReports` | `indexedArguments`, `frameAt`, `hostSetupOnReports` | `DiagonalCalendarCheckedOperation`, `DiagonalCalendarRegisteredSiteOperator` |
| `DiagonalCalendarIssuedRowEmission` | none | `DiagonalRecordedApplicationTerm` |
| `DiagonalCalendarLookupArgumentEmission` | none | `DiagonalRecordedApplicationTerm` |
| `DiagonalCalendarFundedOwnerPair` | `ownerAtRecordedPackets` | none |
| `DiagonalCalendarMeasuredFundedIssue` | `receiverOf`, `measuredIssuedColumn` | none |
| `DiagonalCalendarMeasuredOwnedColumn` | `declaredParameter`, `measuredFundedOwner` | none |
| `DiagonalCalendarOriginalReportHostHistory` | none | `DiagonalRecordedApplicationTerm` |
| `DiagonalCalendarOriginalReportScan` | none | `DiagonalCalendarRegisteredSiteOperator` |
| `DiagonalCalendarOriginalRequestFamily` | none | `DiagonalCalendarCheckedOperation` |
| `DiagonalCalendarOriginalSelectionArgument` | none | `DiagonalRoutingHeaderOperands` |
| `DiagonalCalendarReportGeometryOnOriginalReports` | none | `DiagonalRegisteredNativeGeometryTerms` |
| `DiagonalCalendarReportWordsOnOriginalReports` | none | `DiagonalCalendarCheckedOperation`, `DiagonalCalendarRegisteredSiteOperator` |
| `DiagonalCalendarRequestsOnOriginalStoredReports` | `originalHeaderWidth`, `withOriginalStoredReports`, `originalStoredRequestType`, `originalStoredRequestProof` | `DiagonalCalendarRegisteredSiteOperator` |
| `DiagonalCalendarRosterFromOriginalStoredReports` | none | `DiagonalCalendarCheckedOperation` |
| `DiagonalCalendarStoredOriginalReportFamily` | none | `DiagonalOriginalStoredReportShape`, `DiagonalOriginalStoredSiteIndices` |
| `DiagonalCalendarSuppliedAtRoutes` | `originalPacketRouteTerm` | none |
| `DiagonalCalendarWriterOnOriginalReports` | none | `DiagonalCalendarCheckedOperation`, `DiagonalCalendarRegisteredSiteOperator` |
| `DiagonalHostPublicationAtSiteTerm` | `selectedStage`, `slottedReturn` | none |
| `DiagonalRestoredPublicationState` | none | `public meta import DiagonalRestoredPinStates` |
| `DiagonalStoredOriginalSourceOperands` | `originalFields`, `SignedCalendarAt.storedOriginalInputs`, `SignedCalendarAt.payStoredOriginalReport` | none |
| `DiagonalStoredReportPacking` | `packEarnedOriginalReportAt` | none |

<details>
<summary>Additional compile-time helpers in BorderVNP</summary>

These elaborators call the listed helpers at compile time. The helpers are
marked `meta`, and the listed imports expose ordinary helpers at compile time.

| Module relative to `OAI.Computability.BorderVNP` | Meta definitions | Meta imports |
| --- | --- | --- |
| `DiagonalAttainedReportOperands` | `originalOwner`, `atAttainedOwner` | none |
| `DiagonalCalendarBareReportAssignments` | `namedArgs`, `lookupArg`, `originalCalendarReturns` | none |
| `DiagonalCalendarCanonicalEntryOnOriginalReports` | `entriesOnOriginalReports` | `meta import DiagonalCalendarCheckedOperation`, `meta import DiagonalCalendarRegisteredSiteOperator` |
| `DiagonalCalendarEmissionRowsOnOriginalReports` | `reportWitness`, `actualSlot`, `originalReportWindow`, `fundedOriginalRows` | none |
| `DiagonalCalendarFundedReturnedFields` | `atHead`, `namedOperands`, `fetch`, `pairAt`, `makeReturnedFields` | none |
| `DiagonalCalendarIssuedBareAt` | `bareOnSelectedRoutes` | none |
| `DiagonalCalendarIssuedEvidence` | `originalIssuanceTerm` | none |
| `DiagonalCalendarIssuedOwnerPair` | `ownerTablesOnSelectedRoutes` | none |
| `DiagonalCalendarIssuedPost` | `rosterField`, `writerOnOriginalRoute` | none |
| `DiagonalCalendarIssuedReportRoster` | `argumentsAt`, `retained`, `receiptParameters`, `rosterOfReport`, `onIssuedReport`, `originalGeometry`, `issuedRosterProof` | none |
| `DiagonalCalendarLookupEmissionOwners` | `selectedOwnerObserver` | none |
| `DiagonalCalendarLookupHostKeys` | `inputPosition`, `fieldOn`, `allRegisteredKeys`, `keysAtInitialSelection` | none |
| `DiagonalCalendarMarkersOnOriginalReports` | `projection`, `indexed`, `ownerIndex`, `markerOnField` | none |
| `DiagonalCalendarOriginalEmissionOrdinals` | `fromAssigned`, `allOriginalEmissions` | none |
| `DiagonalCalendarOriginalFieldGeometry` | `serviceAt` | none |
| `DiagonalCalendarOriginalOwnedHostWords` | `operandMap`, `originalProjection`, `originalJointSource` | none |
| `DiagonalCalendarOriginalOwnership` | `argument`, `atHead`, `argumentsOf`, `applyNamed`, `preparedFamilies`, `originalOwnerTerm` | none |
| `DiagonalCalendarOriginalReportFundingAtMarker` | `fundedAtOriginalChecks`, `originalReportRecord`, `fundingAtSourceMarker` | `meta import DiagonalCalendarCheckedOperation`, `meta import DiagonalCalendarRegisteredSiteOperator`, `meta import DiagonalOriginalReportPhysicalRead` |
| `DiagonalCalendarOriginalReportPayment` | `selectObservedCharge` | none |
| `DiagonalCalendarOriginalReportSelection` | `SignedCalendarAt.onEarlierReportedSite`, `earlierWriter` | `public meta import DiagonalCalendarCheckedOperation`, `public meta import DiagonalCalendarRegisteredSiteOperator` |
| `DiagonalCalendarOriginalSelectionCharge` | `routeCheckBinder`, `SignedCalendarAt.originalSelectionParameters`, `nextReportInput`, `reportBundles`, `nativeWindow`, `payReturnedReport`, `chargeOnReturnedSelection` | none |
| `DiagonalCalendarOriginalStoredCoordinateInputs` | none | `meta import DiagonalOriginalStoredReportContext` |
| `DiagonalCalendarOriginalStoredMarkInputs` | `markedOperand`, `sourceRowsIn`, `originalReportMarkBounds` | `meta import DiagonalOriginalStoredReportContext` |
| `DiagonalCalendarPlannerPostOperands` | `rosterField`, `plannerOnOriginalRoute` | none |
| `DiagonalCalendarRegisteredRunsAtClock` | `nativeRunEquality` | none |
| `DiagonalCalendarRunsOnOriginalStoredReports` | `storedOriginalRunBody`, `allStoredReportRuns` | none |
| `DiagonalCalendarSelectedHostPublication` | `inputPosition`, `atSelected`, `bindOriginalFrame`, `calibratedPublication` | none |
| `DiagonalCalendarSuppliedOnOriginalReports` | `issuerOnOriginalReports`, `sourceOfPacket` | `meta import DiagonalCalendarCheckedOperation` |
| `DiagonalCheckedFieldNativeWriter` | `nativeWriterOnCheckedRoutes` | none |
| `DiagonalOriginalCanonicalReportReceipt` | `reportedWordsAtOriginalCells` | `meta import DiagonalCalendarCheckedOperation`, `meta import DiagonalOriginalReportPhysicalRead` |
| `DiagonalOriginalFundedPlacementReturn` | `fundedRowsWithRecordedSlots` | `public meta import DiagonalFundedNativePlacementCast` |
| `DiagonalOriginalOwnerReplayTerm` | `replayParameters`, `replayParameter` | none |
| `DiagonalRestoredPublicationFields` | `fieldsIndex`, `chosenSpecification`, `restorePublicationFields` | none |
| `DiagonalSelectedCandidateWriterResult` | `lookupLevels` | none |
| `DiagonalSelectedLookupProjections` | `reachedLookupProjection` | none |

</details>

The separate [FixedPointTheorems port](../FixedPointTheorems/README.md) records
the OpenAI compatibility patch and the v4.35.0 edit to `child_map_inj`.
The [Lemmata sources](../Lemmata/README.md) already target v4.35.0.
