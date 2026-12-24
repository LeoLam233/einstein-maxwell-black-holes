import NULL_AREA_AFFINE_PARAMETER_FRAME_R3
import NULL_AREA_REGULAR_INVERSE_COVER
import NULL_AREA_REGULAR_PIECE_SIGNED_R2
import NULL_AREA_NULL_IMAGE_DROP_R4

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The local signed area formula, after the geometric pointwise
identity on individual regular inverse charts. The absolute integral
is paid on the entire admitted open family; terminal image nullity
is used on the graph only. -/
theorem nullArea_local_signed_glue
    (F : SpaceModel → SpaceModel) (q : SpaceModel → ℝ)
    {R C T : Set SpaceModel} (hR : MeasurableSet R) (hNE : R.Nonempty)
    (hInj : InjOn F R) (hC : MeasurableSet C) (hdisj : Disjoint R C)
    (hReg : ∀ x ∈ R, ContDiffAt ℝ (1+1) F x ∧ ContDiffAt ℝ (1+1) q x ∧
      (fderiv ℝ F x).det ≠ 0)
    (hCut : volume (F '' T) = 0) (hCrit : volume (F '' C) = 0)
    (v w : SpaceModel → ℝ) (hV : IntegrableOn v (F '' R ∪ F '' T ∪ F '' C))
    (hW0 : ∀ x ∈ C, w x = 0)
    (hPoint : ∀ (e : OpenPartialHomeomorph SpaceModel SpaceModel) (A : Set SpaceModel),
      (e : SpaceModel → SpaceModel) = F → MeasurableSet A → A ⊆ R → A ⊆ e.source →
      (∀ y ∈ F '' A, DifferentiableAt ℝ (q ∘ e.symm) y) →
      ∀ᵐ x ∂volume.restrict A, |(fderiv ℝ F x).det| * v (F x) = w x) :
    IntegrableOn w (R ∪ C) ∧
      (∫ x in R ∪ C, w x) = ∫ x in F '' R ∪ F '' T ∪ F '' C, v x := by
  obtain ⟨e,A,he,hA,hAD,hAI,hUnion⟩ := nullArea_regular_inverse_cover hR hNE hInj hReg
  have him : (⋃ n, F '' A n) = F '' R := by rw [← image_iUnion,hUnion]
  have hV' : IntegrableOn v (⋃ n, F '' A n) := by
    rw [him]
    exact hV.mono_set (subset_union_left.trans subset_union_left)
  have hAint (n : ℕ) : IntegrableOn w (A n) ∧
      (∫ x in A n, ‖w x‖) = (∫ y in F '' A n, ‖v y‖) ∧
      (∫ x in A n, w x) = (∫ y in F '' A n, v y) := by
    obtain ⟨ham,hsub,has,_,hDiff⟩ := hA n
    exact nullArea_regular_piece_signed volume (A n) F (fderiv ℝ F) ham
      (fun x hx => ((hReg x (hsub hx)).1.differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt)
      (hInj.mono hsub) v w (hV'.mono_set (subset_iUnion (fun n => F '' A n) n))
      (hPoint (e n) (A n) (he n) ham hsub has
        (fun y hy => (hDiff y hy).differentiableAt (by decide)))
  have hGlue := rayFlux_countable_signed_transport volume volume A (fun n => F '' A n)
    (fun n => (hA n).1) (fun n => (hA n).2.2.2.1) hAD hAI w v hV'
    (fun n => (hAint n).1) (fun n => (hAint n).2.1) (fun n => (hAint n).2.2)
  rw [hUnion,him] at hGlue
  have hzero : w =ᵐ[volume.restrict C] (0 : SpaceModel → ℝ) := by
    filter_upwards [ae_restrict_mem hC] with x hx
    exact hW0 x hx
  have hIC : IntegrableOn w C := (integrable_zero _ _ _).congr hzero.symm
  refine ⟨hGlue.1.union hIC,?_⟩
  have hZero : (∫ x in C, w x) = 0 := (integral_congr_ae hzero).trans (by simp)
  rw [setIntegral_union hdisj hC hGlue.1 hIC,hZero,add_zero]
  exact hGlue.2.trans (nullArea_flux_drop_null_images volume F hCut hCrit v).2.symm

end
end EMClassification
#print axioms EMClassification.nullArea_local_signed_glue
