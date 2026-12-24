import TOD4_TOD5_S1_ACTUAL_TRUE_VERTICAL_PRODUCT_COORDINATE_CAN_USE_ITS_ACTUAL_TEMPORAL_HEIGHT_WITHOUT_CHANGING_ORBITS_R2
import TOD4_S1_ACTUAL_EXISTING_ROOM_INVERSE_FROM_NATIVE_JET

open Set Filter Function Topology ContinuousLinearMap
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- Changing from elapsed native time to the literal first
temporal height fixes all transverse labels. Its actual
derivative is a triangular shear with its true inverse,
so the same reparametrized physical box has not lost its
invertible chart jet or its smooth inverse. -/
theorem actualS1_same_exact_temporal_clock_retains_the_native_product_invertible_jet_and_smooth_inverse
    (E : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel)
    (Φ : SpaceTimeModel×ℝ→SpaceTimeModel) (f : SpaceModel→SpaceTimeModel)
    (τ : SpaceTimeModel→ℝ) (V : Set SpaceModel) (Vo : IsOpen V) (z : SpaceModel) (Z : z∈V)
    (C : ContDiffOn ℝ ∞ (τ∘f) V) (pE : (0,z)∈E.source)
    (ES : ContDiffAt ℝ ∞ E (0,z))
    (J : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel)
    (ED : HasFDerivAt E J.toContinuousLinearMap (0,z))
    (read : ∀ p∈E.source,E p=Φ (f p.2,p.1)∧τ (E p)=τ (f p.2)+p.1) :
    ∃ F : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel,
      (τ (f z),z)∈F.source ∧ F (τ (f z),z)=E (0,z) ∧
      (∀ p∈F.source,p.2∈V∧τ (F p)=p.1∧F p=Φ (f p.2,p.1-τ (f p.2))) ∧
      ContDiffAt ℝ ∞ F (τ (f z),z) ∧ ContDiffAt ℝ ∞ F.symm (E (0,z)) ∧
      ∃ L : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel,HasFDerivAt F L.toContinuousLinearMap (τ (f z),z) := by
  obtain ⟨F,FQ,FR⟩ := actualS1_same_native_vertical_product_reparametrizes_by_its_exact_temporal_height
    E Φ f τ V Vo z Z C.continuousOn pE read
  let b := τ∘f
  let q := (τ (f z),z)
  let a : ℝ×SpaceModel→ℝ×SpaceModel := fun x=>(x.1-b x.2,x.2)
  have aQ : a q=(0,z) := Prod.ext (sub_self _) rfl
  have EVal : F q=E (0,z) := by
    rw [(FR q FQ).2.2,(read (0,z) pE).1]
    change Φ (f z,τ (f z)-τ (f z))=Φ (f z,0)
    rw [sub_self]
  have bS := C.contDiffAt (Vo.mem_nhds Z)
  have aS : ContDiffAt ℝ ∞ a q :=
    (contDiffAt_fst.sub (bS.comp q contDiffAt_snd)).prodMk contDiffAt_snd
  let B := fderiv ℝ b z
  let K := ((ContinuousLinearMap.fst ℝ ℝ SpaceModel)-B.comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel)).prod
    (ContinuousLinearMap.snd ℝ ℝ SpaceModel)
  let K' := ((ContinuousLinearMap.fst ℝ ℝ SpaceModel)+B.comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel)).prod
    (ContinuousLinearMap.snd ℝ ℝ SpaceModel)
  let A : (ℝ×SpaceModel)≃L[ℝ](ℝ×SpaceModel) := ContinuousLinearEquiv.equivOfInverse K K'
    (fun x=>by change ((x.1-B x.2)+B x.2,x.2)=x; rw [sub_add_cancel])
    (fun x=>by change ((x.1+B x.2)-B x.2,x.2)=x; rw [add_sub_cancel_right])
  have aD : HasFDerivAt a A.toContinuousLinearMap q := by
    let P := ContinuousLinearMap.fst ℝ ℝ SpaceModel
    let Q := ContinuousLinearMap.snd ℝ ℝ SpaceModel
    have bD : HasFDerivAt b B (Q q) := (bS.differentiableAt (by simp)).hasFDerivAt
    have BQ : HasFDerivAt (b∘Q) (B.comp Q) q := bD.comp q Q.hasFDerivAt
    have T : HasFDerivAt (fun x=>((P-b∘Q) x,Q x)) ((P-B.comp Q).prod Q) q :=
      (P.hasFDerivAt.sub BQ).prodMk Q.hasFDerivAt
    change HasFDerivAt a K q
    exact T
  have trans : F=ᶠ[𝓝 q] E∘a := by
    have nearby : ∀ᶠ x in 𝓝 q,a x∈E.source :=
      aS.continuousAt.tendsto.eventually (by rw [aQ]; exact E.open_source.eventually_mem pE)
    filter_upwards [nearby,F.open_source.eventually_mem FQ] with x X Y
    exact ((FR x Y).2.2).trans (read (a x) X).1.symm
  let L := A.trans J
  have ES' : ContDiffAt ℝ ∞ E (a q) := by rwa [aQ]
  have ED' : HasFDerivAt E J.toContinuousLinearMap (a q) := by rwa [aQ]
  have FS : ContDiffAt ℝ ∞ F q := (ES'.comp q aS).congr_of_eventuallyEq trans
  have FD : HasFDerivAt F L.toContinuousLinearMap q :=
    (ED'.comp q aD).congr_of_eventuallyEq trans
  have IS := actualS1_existing_room_inverse_is_smooth_from_same_forward_jet F q FQ FS L FD
  rw [EVal] at IS
  exact ⟨F,FQ,EVal,FR,FS,IS,L,FD⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_exact_temporal_clock_retains_the_native_product_invertible_jet_and_smooth_inverse
