
import C30RTod5TheOriginalLogCutDepthsGiveTheExactThreePhysicalRatioBandsAndOneFixedRetainedCausalCoreR2
import C30RTod5TheOriginalSwitchBufferSeparatesTheActualOldAndJoinedFutureColumnsR2

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {Q I T E:Type*}[TopologicalSpace Q][Fintype I]
  [NormedAddCommGroup E][NormedSpace ℝ E]{Y:I→Type*}[∀i,TopologicalSpace (Y i)]

/-- Closed slabs for the actual observer cutoff come from the original
closed deep collars, not from assuming the terminal angular chart is
closed. Each earlier causal point has radius one, away from the switch. -/
theorem c30rTod5_the_same_true_radius_pays_the_original_buffer_closure_exact_gap_and_unmodified_core_before_selecting_the_filled_paths
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(b c:I→ℝ)
    (bc:∀i,b i+1+Real.log 8<c i)
    (af:I→Bool)(φ:I→ℝ→ℝ)(v:I→ℝ)
    (head:∀i,φ i (b i)=1)(anti:∀i,StrictAnti (φ i))
    (ratio:∀i x,let σ:ℝ:=if af i then 1 else -1
      φ i x=v i*(Real.exp (σ*x)-Real.exp (σ*c i)))
    (oldClosed:∀i,IsClosed {q:Q | q∈(e i).source ∧ b i≤(e i q).1})
    (X:C30RTod5SamePhysicalCutRadius e c φ)
    (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q T E)
    (L:(ℝ×E)≃L[ℝ]SpaceModel)(R:C30RTod5ActualSameTruncationShellRoster A L I)
    (sides:∀i,R.side i=Subtype.val ⁻¹' (e i).source)
    (scale:∀i,
      let g:=(c30rTod5PhysicalDepthGap (af i) (c i) (b i))⁻¹
      let ε:=c30rTod5OriginalRatioScale (af i) (c i)
      R.hiOpen i=g*(if af i then 5*ε/2 else ε)):
    (∀i,R.hiOpen i<1) ∧
    (∀i x,φ i x=(c30rTod5PhysicalDepthGap (af i) (c i) (b i))⁻¹*
      c30rTod5PhysicalDepthGap (af i) (c i) x) ∧
    (∀i,IsClosed {q:c30rTod5SameOriginalCut e c | q∈R.side i ∧ X.radius q.val≤R.observerBufferRadius i}) ∧
    ∀q:c30rTod5SameOriginalCut e c,(∀i,q.val∈(e i).source→(e i q.val).1<b i)→q∉R.baseClosed :=by
  let K:=c30rTod5SameOriginalCut e c
  have physical(i:I):=c30rTod5_the_true_log_depths_force_the_actual_fixed_ratio_model_band_scales_and_the_same_old_reference_rim
    (af i) (b i) (b i+1/2) (c i) (by linarith) (by linarith only [bc i])
  have hi(i:I):R.hiOpen i<1:=by
    rw [scale i]
    exact (physical i).2.2.2.2.2.2.2.2.1.trans (physical i).2.2.2.2.2.2.2.2.2.1
  have r1(i:I)(q:Q)(S:q∈(e i).source)(H:(e i q).1≤b i):X.radius q=1:=by
    have u:1≤φ i ((e i q).1):=(head i).symm.le.trans ((anti i).antitone H)
    rw [X.exactClippedRadius i q S,min_eq_left (u.trans (le_max_right _ _))]
  refine ⟨hi,fun i=>((physical i).2.2.2.2.2.2.2.2.2.2 (φ i) (v i) (head i) (ratio i)).2,?_,?_⟩
  · intro i
    have buf:R.observerBufferRadius i<R.hiOpen i:=by
      unfold C30RTod5ActualSameTruncationShellRoster.observerBufferRadius
      linarith only [R.hiLtOpen i]
    let D:Set K:=(Subtype.val:K→Q) ⁻¹' {q:Q | q∈(e i).source ∧ b i≤(e i q).1}
    let V:Set K:={q:K | X.radius q.val≤R.observerBufferRadius i}
    have DC:IsClosed D:=(oldClosed i).preimage continuous_subtype_val
    have VC:IsClosed V:=isClosed_le (X.continuousRadius.comp continuous_subtype_val) continuous_const
    have eq:{q:K | q∈R.side i ∧ X.radius q.val≤R.observerBufferRadius i}=D∩V:=by
      ext q
      change (q∈R.side i ∧ X.radius q.val≤R.observerBufferRadius i)↔_
      rw [sides i]
      constructor
      · rintro ⟨S,H⟩
        have h:b i≤(e i q.val).1:=by
          by_contra! u
          rw [r1 i q.val S u.le] at H
          exact (not_le.mpr (buf.trans (hi i))) H
        exact ⟨⟨S,h⟩,H⟩
      · rintro ⟨⟨S,_⟩,H⟩
        exact ⟨S,H⟩
    rw [eq]
    exact DC.inter VC
  · intro q H B
    obtain ⟨i,I,small⟩:=mem_iUnion.mp B
    have S:q.val∈(e i).source:=by
      rw [sides i] at I
      exact I
    change X.radius q.val≤R.hi i at small
    rw [r1 i q.val S (H i S).le] at small
    exact (not_le.mpr ((R.hiLtOpen i).trans (hi i))) small

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_radius_pays_the_original_buffer_closure_exact_gap_and_unmodified_core_before_selecting_the_filled_paths
