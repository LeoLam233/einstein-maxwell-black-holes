import DOC_ACTUAL_TAIL_QUOTIENT_OPEN_R2
import DOC_ACTUAL_FLOWBOX_SMOOTH_PRODUCT

open Set
open scoped Manifold ContDiff Topology
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def ClassificationInput.actualOpenTailTube (H : ClassificationInput (M:=M) (S:=S)) :
    Set H.outside :=
  Subtype.val ⁻¹' saturation H.flow (endTail H.selectedEnd.ι H.R)

theorem ClassificationInput.actualOpenTailTube_eq_preimage
    (H : ClassificationInput (M:=M) (S:=S)) :
    H.actualOpenTailTube = H.actualOrbitProjection ⁻¹' range H.actualTailQuotient := by
  ext p
  constructor
  · intro hp
    obtain ⟨s,_,⟨x,hx,rfl⟩,hs⟩ := hp
    let x₀ : H.FarLabel := ⟨x,hx⟩
    refine ⟨x₀, Quotient.sound ⟨s,?_⟩⟩
    rw [H.actualTailCut_val]
    exact hs
  · rintro ⟨x,hx⟩
    obtain ⟨s,hs⟩ := Quotient.exact hx
    change H.flow.eval s (H.actualTailCut x).val.val = p.val at hs
    rw [H.actualTailCut_val] at hs
    exact ⟨s,H.selectedEnd.ι x.val,⟨x.val,x.property,rfl⟩,hs⟩

theorem ClassificationInput.actualOpenTailTube_isOpen
    (H : ClassificationInput (M:=M) (S:=S)) :
    IsOpen H.actualOpenTailTube := by
  rw [H.actualOpenTailTube_eq_preimage]
  have hπ : Continuous H.actualOrbitProjection := H.actualOutsideOrbitOpenProjection.continuous
  exact H.actualTailQuotient_openEmbedding.isOpen_range.preimage hπ

theorem ClassificationInput.actualOpenTailTube_product
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃ e : (ℝ × H.FarLabel) ≃ₜ H.actualOpenTailTube,
      ∀ a, (e a).val.val = H.flow.eval a.1 (H.selectedEnd.ι a.2.val) := by
  let Q := OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  let N := H.actualOutsideOpen
  let π : N → Q := H.actualOrbitProjection
  let W := H.actualOpenTailTube
  let V := range H.actualTailQuotient
  let E : H.FarLabel ≃ₜ V := H.actualTailQuotient_openEmbedding.isEmbedding.toHomeomorph
  let B : H.FarLabel → N := fun x => (H.actualTailCut x).val
  have bval (x : H.FarLabel) : (B x).val = H.selectedEnd.ι x.val := H.actualTailCut_val x
  have br (x : H.FarLabel) : (E x).val = π (B x) := rfl
  have hb : Continuous B := by
    apply continuous_induced_rng.mpr
    have hb₀ : Continuous (fun x : H.FarLabel => H.selectedEnd.ι x.val) :=
      H.selectedEnd.smooth.continuousOn.comp_continuous continuous_subtype_val
        (fun x => H.beyond_original_radius.trans x.property)
    have eq : Subtype.val ∘ B = (fun x : H.FarLabel => H.selectedEnd.ι x.val) := funext bval
    exact eq.symm ▸ hb₀
  have hπ : Continuous π := H.actualOutsideOrbitOpenProjection.continuous
  obtain ⟨t,ht,J,hJf,hJi,JT,J0⟩ := H.actualSmoothAffineProduct
  have readT (p : N) : (J p).1 = t p := congrArg Prod.fst (JT p)
  have readQ (p : N) : (J p).2 = π p := congrArg Prod.snd (JT p)
  let j (a : ℝ × H.FarLabel) : N := J.symm (a.1 + t (B a.2),(E a.2).val)
  have jT (a : ℝ × H.FarLabel) : t (j a) = a.1+t (B a.2) := by
    rw [← readT]
    exact congrArg Prod.fst (J.apply_symm_apply _)
  have jQ (a : ℝ × H.FarLabel) : π (j a) = (E a.2).val := by
    rw [← readQ]
    exact congrArg Prod.snd (J.apply_symm_apply _)
  let f (a : ℝ × H.FarLabel) : W := ⟨j a,by
    change j a ∈ H.actualOpenTailTube
    rw [H.actualOpenTailTube_eq_preimage]
    change π (j a) ∈ V
    rw [jQ]
    exact (E a.2).property⟩
  let R (p : W) : V := ⟨π p.val,by
    have h := p.property
    change p.val ∈ H.actualOpenTailTube at h
    rw [H.actualOpenTailTube_eq_preimage] at h
    exact h⟩
  let x (p : W) : H.FarLabel := E.symm (R p)
  let g (p : W) : ℝ × H.FarLabel := (t p.val - t (B (x p)),x p)
  have hₓ (a : ℝ × H.FarLabel) : x (f a) = a.2 := by
    have eq : R (f a) = E a.2 := Subtype.ext (jQ a)
    change E.symm (R (f a)) = a.2
    rw [eq,E.symm_apply_apply]
  have hl (a : ℝ × H.FarLabel) : g (f a) = a := by
    apply Prod.ext
    · change t (j a) - t (B (x (f a))) = a.1
      rw [hₓ,jT,add_sub_cancel_right]
    · exact hₓ a
  have hr (p : W) : f (g p) = p := by
    apply Subtype.ext
    let pN : N := p.val
    change J.symm (t pN-t (B (x p))+t (B (x p)),(E (x p)).val) = pN
    apply J.injective
    rw [J.apply_symm_apply]
    have q : (E (x p)).val = π pN :=
      congrArg (fun z : V => z.val) (E.apply_symm_apply (R p))
    have e : (t pN-t (B (x p))+t (B (x p)),(E (x p)).val) = (t pN,π pN) :=
      Prod.ext (sub_add_cancel _ _) q
    exact e.trans (JT pN).symm
  have hE : Continuous (fun x : H.FarLabel => (E x).val) :=
    continuous_subtype_val.comp E.continuous
  have hf : Continuous f := by
    apply continuous_induced_rng.mpr
    exact hJi.continuous.comp
      ((continuous_fst.add ((ht.continuous.comp hb).comp continuous_snd)).prodMk
        (hE.comp continuous_snd))
  have hW : Continuous (fun p : W => p.val) := continuous_subtype_val
  have hR : Continuous R := by
    apply continuous_induced_rng.mpr
    exact hπ.comp hW
  have hx : Continuous x := E.symm.continuous.comp hR
  have hg : Continuous g :=
    ((ht.continuous.comp hW).sub ((ht.continuous.comp hb).comp hx)).prodMk hx
  let homeo : (ℝ × H.FarLabel) ≃ₜ W :=
    { toFun := f, invFun := g, left_inv := hl, right_inv := hr,
      continuous_toFun := hf, continuous_invFun := hg }
  refine ⟨homeo,?_⟩
  intro a
  have jBase : J.symm (t (B a.2),(E a.2).val) = B a.2 := by
    rw [br,← JT (B a.2),J.symm_apply_apply]
  have base := J0 (t (B a.2)) (E a.2).val
  rw [jBase,bval] at base
  change (j a).val = H.flow.eval a.1 (H.selectedEnd.ι a.2.val)
  change (J.symm (a.1+t (B a.2),(E a.2).val)).val = _
  rw [J0,H.flow.add,← base]

end EMClassification

#print axioms EMClassification.ClassificationInput.actualOpenTailTube_eq_preimage
#print axioms EMClassification.ClassificationInput.actualOpenTailTube_isOpen
#print axioms EMClassification.ClassificationInput.actualOpenTailTube_product
