import C30RTod5TheActualMatchedOriginalClockAndItsOwnEndPhasesPayOneWholeTrueCofinalPhysicalFillingFamilyR2
import C30RTod5TheSameOriginalCausalWindowBoundsEveryCofinalOldHeightOnlyOnItsLiteralCoreR4

namespace EMClassification.Tod4
open Set Function Filter Topology
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {Q I:Type*}[TopologicalSpace Q][Fintype I] {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
variable {J E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]

/-- The actual cofinal source is already open on the original orbit
space. A fixed causal tube retained in this set never touches an
artificial switch on either copy of the same installed cut. -/
theorem c30rTod5_the_native_log_head_is_an_open_wholly_old_region_for_the_very_same_filled_cut
    (C:ActualGraphNativeLogClockCollars Q I)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(b c:I→ℝ)
    (room:∀i,(C.room i:Set Q)=(e i).source)
    (depth:∀i q,C.depth i q=(e i q).1)
    (start:∀i,C.start i≤b i)(bc:∀i,b i<c i)
    (φ:I→ℝ→ℝ)(anti:∀i,StrictAnti (φ i))(one:∀i,φ i (b i)=1)
    (X:C30RTod5SamePhysicalCutRadius e c φ)
    (L:(ℝ×E)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q J E)
    (R:C30RTod5ActualSameTruncationShellRoster A L I)
    (side:∀i,R.side i=Subtype.val ⁻¹' (e i).source)
    (high:∀i,R.hi i<1) :
    let U:={q:Q|∀i,q∈(e i).source→(e i q).1<b i}
    IsOpen U ∧
    ∃ UI:U⊆c30rTod5SameOriginalCut e c,
      ∀q (hu:q∈U),(⟨q,UI hu⟩:c30rTod5SameOriginalCut e c)∉R.baseClosed :=by
  classical
  intro U
  have Uc:U=(⋃i,((C.room i:Set Q)∩(C.depth i) ⁻¹' Ici (b i)))ᶜ:=by
    ext q
    constructor
    · intro h H
      obtain ⟨i,hi⟩:=mem_iUnion.mp H
      exact (not_le_of_gt (h i (room i ▸ hi.1))) ((depth i q) ▸ hi.2)
    · intro h i hi
      by_contra! bad
      apply h
      refine mem_iUnion.mpr ⟨i,(room i).symm ▸ hi,?_⟩
      change b i≤C.depth i q
      rwa [depth i q]
  refine ⟨?_,?_⟩
  · rw [Uc]
    exact (isClosed_iUnion_of_finite (fun i=>C.closedHigh i (b i) (start i))).isOpen_compl
  have cut:U⊆c30rTod5SameOriginalCut e c:=by
    intro q h z
    obtain ⟨i,zi⟩:=mem_iUnion.mp z
    exact (not_lt_of_ge ((h i zi.1).trans (bc i)).le) zi.2
  refine ⟨cut,?_⟩
  intro q h z
  obtain ⟨i,zi⟩:=mem_iUnion.mp z
  have sideIn:(⟨q,cut h⟩:c30rTod5SameOriginalCut e c)∈R.side i:=zi.1
  rw [side i] at sideIn
  have ei:q∈(e i).source:=sideIn
  have v:1<φ i ((e i q).1):=(one i) ▸ anti i (h i ei)
  have r:X.radius q=1:=by
    rw [X.exactClippedRadius i q ei,min_eq_left (v.le.trans (le_max_right _ _))]
  have H:X.radius q≤R.hi i:=zi.2
  rw [r] at H
  exact (high i).not_ge H

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_native_log_head_is_an_open_wholly_old_region_for_the_very_same_filled_cut
