import DOC_ACTUAL_FLOWBOX_SMOOTH_PRODUCT
import DOC_ACTUAL_FIXED_END_COMPACT_BRACKET_R2

open Set
open scoped Manifold ContDiff
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualClosedCutProjection_proper
    (H : ClassificationInput (M:=M) (S:=S)) (C : Set H.outside)
    (closedC : IsClosed C) (onCut : C ⊆ H.cutInExterior) :
    IsProperMap (fun p : C => H.actualOrbitProjection p.val) := by
  let N := H.actualOutsideOpen
  let Q := OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ((⊤ : ENat) : WithTop ENat) Q := H.actualOrbitIsManifold
  let _ : T2Space Q := H.actualOutsideOrbitT2
  let _ : SecondCountableTopology Q := H.actualOutsideOrbitSecondCountable
  let π : N → Q := H.actualOrbitProjection
  have hπ : Continuous π := H.actualOrbitProjection_smooth.continuous
  obtain ⟨t,_,e,_,hinv,coord,flow⟩ := H.actualSmoothAffineProduct
  let σ : Q → N := fun q => e.symm (0,q)
  have hσ : Continuous σ := hinv.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨x,hx⟩ := NormedSpace.exists_lt_norm ℝ SpaceModel H.R
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hπ.comp continuous_subtype_val,?_⟩
  intro K hK
  have hσK : IsCompact (σ '' K) := hK.image hσ
  obtain ⟨a,b,bracket⟩ := H.actualFixedEndCompactBracket x hx (σ '' K) hσK
  have slab : IsCompact (e.symm '' (Icc (-b) (-a) ×ˢ K)) :=
    (isCompact_Icc.prod hK).image hinv.continuous
  have hB : IsCompact (C ∩ π ⁻¹' K) := by
    apply slab.of_isClosed_subset (closedC.inter (hK.isClosed.preimage hπ))
    rintro p ⟨hp,hq⟩
    have hq' : π p ∈ K := hq
    have hσq : σ (π p) ∈ σ '' K := ⟨π p,hq',rfl⟩
    have hv : e.symm (t p,π p) = p := by
      rw [← coord p]
      exact e.symm_apply_apply p
    have arrive : H.flow.eval (t p) (σ (π p)).val = p.val :=
      (flow (t p) (π p)).symm.trans (congrArg Subtype.val hv)
    have bound := H.actualCutOrbitShiftBound x hx (onCut hp)
      (bracket (σ (π p)) hσq).1 (bracket (σ (π p)) hσq).2 arrive
    exact ⟨(t p,π p),⟨bound,hq'⟩,hv⟩
  have heq : (Subtype.val : C → N) ⁻¹' (C ∩ π ⁻¹' K) =
      (fun p : C => H.actualOrbitProjection p.val) ⁻¹' K := by
    ext p
    change (p.val ∈ C ∧ π p.val ∈ K) ↔ π p.val ∈ K
    exact and_iff_right p.property
  rw [← heq]
  exact closedC.isClosedEmbedding_subtypeVal.isCompact_preimage hB

theorem ClassificationInput.actualCutComponentProjection_proper
    (H : ClassificationInput (M:=M) (S:=S)) (p₀ : H.outside)
    (hp₀ : p₀ ∈ H.cutInExterior) :
    IsProperMap (fun p : H.cutComponent p₀ => H.actualOrbitProjection p.val) :=
  H.actualClosedCutProjection_proper (H.cutComponent p₀) (H.cutComponent_closed p₀ hp₀)
    (connectedComponentIn_subset _ _)

end EMClassification

#print axioms EMClassification.ClassificationInput.actualClosedCutProjection_proper
#print axioms EMClassification.ClassificationInput.actualCutComponentProjection_proper
