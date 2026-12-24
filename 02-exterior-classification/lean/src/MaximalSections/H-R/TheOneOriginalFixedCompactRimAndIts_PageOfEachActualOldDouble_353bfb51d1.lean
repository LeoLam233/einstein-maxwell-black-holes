import C30RTod5OneFixedOriginalRetainedRimComparisonClockExtendsToEveryPhysicalFillWithoutChangingItsNativeGermOnTheWholeBuffer
import C30RTod5OneFixedOriginalLogarithmicTerminalRimChoosesItsWholeCompactComparisonSlabAndOpenBufferBeforeAnyLaterFilling

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {Q D:Type*}[TopologicalSpace Q][TopologicalSpace D][T2Space D][CompactSpace D]
 [ChartedSpace SpaceModel Q][IsManifold CutModel ∞ Q][ChartedSpace SpaceModel D][IsManifold CutModel ∞ D]

/-- Identify the identical fixed physical compact wall on one
retained page. Its original log radius is extended on the actual
compact carrier only to satisfy global test bookkeeping, keeping
the precise germ on the entire fixed buffer. The only boundary
of the lifted test slab corresponds to the original fixed wall. -/
theorem c30rTod5_one_fixed_true_comparison_slab_and_buffer_lift_inside_its_exact_actual_old_page_with_its_same_logarithmic_germ
    (P:OpenPartialHomeomorph Q D)(Ps:ContMDiffOn CutModel CutModel ∞ P.symm P.target)
    (K V B O:Set Q)(Kc:IsCompact K)(Vo:IsOpen V)(Bc:IsCompact B)(Oo:IsOpen O)
    (KV:K⊆V)(VB:V⊆B)(BO:B⊆O)(OP:O⊆P.source)
    (ell:Q→ℝ)(ellS:ContMDiffOn CutModel RModel ∞ ell O)(r:ℝ)
    (rim:∀q∈K\interior K,r≤|ell q|):
    let K₁:=P '' K
    let V₁:=P '' V
    IsCompact K₁ ∧ IsOpen V₁ ∧ K₁⊆V₁ ∧
      ∃E:D→ℝ,ContMDiff CutModel RModel ∞ E ∧
        (∀x∈P '' B,E=ᶠ[𝓝 x]ell∘P.symm) ∧
        (∀x∈K₁\interior K₁,r≤|E x|) ∧
        (∀q∈K,E (P q)=ell q):=by
  intro K₁ V₁
  let O₁:=P '' O
  have A:K⊆P.source:=KV.trans (VB.trans (BO.trans OP))
  have P_B:B⊆P.source:=BO.trans OP
  have P_V:V⊆P.source:=VB.trans P_B
  have ox (U:Set Q)(Uo:IsOpen U)(UP:U⊆P.source):IsOpen (P '' U):=by
    have h:=P.isOpen_image_of_subset_source Uo UP
    exact h
  have O₁o:IsOpen O₁:=ox O Oo OP
  have V₁o:IsOpen V₁:=ox V Vo P_V
  have b₁c:IsCompact (P '' B):=Bc.image_of_continuousOn (P.continuousOn.mono P_B)
  have inTarget:O₁⊆P.target:=by
    rintro x ⟨q,Q,rfl⟩
    exact P.map_source (OP Q)
  have read:MapsTo P.symm O₁ O:=by
    rintro x ⟨q,Q,rfl⟩
    rw [P.left_inv (OP Q)]
    exact Q
  have E₁:ContMDiffOn CutModel RModel ∞ (ell∘P.symm) O₁:=
    ellS.comp (Ps.mono inTarget) read
  obtain ⟨E,Es,Ke,_⟩:=c30rTod5_a_fixed_old_rim_observer_height_keeps_its_entire_true_native_germ_while_becoming_one_smooth_clock_on_the_actual_filling
    O₁ (P '' B) O₁o b₁c.isClosed (image_mono BO) (ell∘P.symm) E₁
  refine ⟨Kc.image_of_continuousOn (P.continuousOn.mono A),V₁o,image_mono KV,E,Es,Ke,?_,?_⟩
  · rintro x ⟨⟨q,Q,rfl⟩,xout⟩
    have bq:q∈B:=VB (KV Q)
    have eq:E (P q)=ell q:= (Ke (P q) ⟨q,bq,rfl⟩).self_of_nhds.trans (congrArg ell (P.left_inv (A Q)))
    rw [eq]
    refine rim q ⟨Q,?_⟩
    intro iq
    have shell:IsOpen (P '' interior K):=ox _ isOpen_interior (interior_subset.trans A)
    exact xout (mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (shell.mem_nhds ⟨q,iq,rfl⟩) (image_mono interior_subset)))
  · intro q Q
    exact (Ke (P q) ⟨q,VB (KV Q),rfl⟩).self_of_nhds.trans (congrArg ell (P.left_inv (A Q)))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_fixed_true_comparison_slab_and_buffer_lift_inside_its_exact_actual_old_page_with_its_same_logarithmic_germ
