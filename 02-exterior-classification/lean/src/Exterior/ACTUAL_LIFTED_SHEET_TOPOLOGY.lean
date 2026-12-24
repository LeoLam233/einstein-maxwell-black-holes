import GEODESIC_ACTUAL_NORMAL_STATION

open Set Function Filter
open scoped Topology
namespace EMClassification

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Lifting an open parametrization to a covering gives an open
parametrization. Local injectivity is needed only at the given lift. -/
theorem actual_sheet_openMap (P : Y → X) (hp : IsLocalHomeomorph P)
    (f : Z → Y) (hf : Continuous f) (hg : IsOpenMap (P ∘ f)) :
    IsOpenMap f := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨W,hW,he⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.mp hp (f z)
  let V := U ∩ f ⁻¹' interior W
  have hV : IsOpen V := hU.inter (isOpen_interior.preimage hf)
  have hzV : z ∈ V := ⟨hz,mem_interior_iff_mem_nhds.mpr hW⟩
  have hm : P (f z) ∈ (P ∘ f) '' V := ⟨z,hzV,rfl⟩
  have hN := hp.continuous.continuousAt.preimage_mem_nhds ((hg _ hV).mem_nhds hm)
  filter_upwards [hW,hN] with u hu hu'
  obtain ⟨v,hv,hvu⟩ := hu'
  have heq : (⟨f v,interior_subset hv.2⟩ : W) = ⟨u,hu⟩ := he.injective hvu
  exact ⟨v,hv.1,congrArg Subtype.val heq⟩

/-- Closedness for an individual lifted sheet of the closed tail.
The projected image is closed; on its full preimage the desired
sheet is the equality locus of two continuous maps into the actual
Hausdorff covering. No compactness of the time axis is required. -/
theorem actual_sheet_closed [T2Space Y] (P : Y → X) (hp : Continuous P)
    (f : Z → Y) (hf : Continuous f) (hg : Topology.IsEmbedding (P ∘ f))
    (K : Set Z) (hK : IsClosed ((P ∘ f) '' K)) :
    IsClosed (f '' K) := by
  let D := P ⁻¹' ((P ∘ f) '' K)
  have hD : IsClosed D := hK.preimage hp
  let e := hg.toHomeomorph
  have hr (u : D) : P u.val ∈ range (P ∘ f) := by
    obtain ⟨a,_,ha⟩ := u.property
    exact ⟨a,ha⟩
  let g := fun u : D => (⟨P u.val,hr u⟩ : range (P ∘ f))
  have hc : Continuous g := (hp.comp continuous_subtype_val).subtype_mk _
  let A := {u : D | u.val = f (e.symm (g u))}
  have ha : IsClosed A := isClosed_eq continuous_subtype_val
    (hf.comp (e.symm.continuous.comp hc))
  have eq : f '' K = Subtype.val '' A := by
    ext u
    constructor
    · rintro ⟨v,hv,rfl⟩
      let w : D := ⟨f v,v,hv,rfl⟩
      have hg' : g w = e v := rfl
      refine ⟨w,?_,rfl⟩
      change f v = f (e.symm (g w))
      rw [hg',e.symm_apply_apply]
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨v,hv,he⟩ := w.property
      have hg' : g w = e v := Subtype.ext he.symm
      change w.val = f (e.symm (g w)) at hw
      rw [hg',e.symm_apply_apply] at hw
      exact ⟨v,hv,hw.symm⟩
  rw [eq]
  exact hD.isClosedEmbedding_subtypeVal.isClosedMap A ha

end EMClassification
#print axioms EMClassification.actual_sheet_openMap
#print axioms EMClassification.actual_sheet_closed
