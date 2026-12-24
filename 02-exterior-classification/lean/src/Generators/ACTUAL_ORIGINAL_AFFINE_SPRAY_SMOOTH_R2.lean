import TOD6_HORIZON_ACTUAL_AFFINE_METRIC_CONNECTION_SMOOTH_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_AFFINE_CHART_IVP_SMOOTH_R2

open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section

private theorem affine_smooth_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (T : Finset Ix4)
    (f : Ix4 → E → F) (hf : ∀ i ∈ T, ContDiffOn ℝ ∞ (f i) U) :
    ContDiffOn ℝ ∞ (fun x => ∑ i ∈ T, f i x) U := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c := (0:F)))
  | insert a K ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem affine_smooth_factor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set SpaceTimeModel} {f : SpaceTimeModel → ℝ} (h : ContDiffOn ℝ ∞ f U) (a : F) :
    ContDiffOn ℝ ∞ (fun x => f x • a) U := h.smul contDiffOn_const

/-- Higher smoothness of the same Lorentz affine spray, using the
actual coordinate coefficients and the inverse of that same matrix. -/
theorem horizon_written_spray_contDiffOn
    (G : Cov2) {O : Set SpaceTimeModel} (hO : IsOpen O)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) O)
    (hDet : ∀ x ∈ O, (G x).det ≠ 0) :
    ContDiffOn ℝ ∞ (geodesicField G) ((Prod.fst : GeodesicState → SpaceTimeModel) ⁻¹' O) := by
  let U := (Prod.fst : GeodesicState → SpaceTimeModel) ⁻¹' O
  have hΓ : ContDiffOn ℝ ∞ (chartGamma G) O := by
    unfold chartGamma
    apply affine_smooth_sum
    intro a _
    apply affine_smooth_sum
    intro i _
    apply affine_smooth_sum
    intro j _
    exact affine_smooth_factor (horizon_written_christoffel_contDiffOn G hO hG hDet a i j) _
  have hΓ' := hΓ.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : GeodesicState → SpaceTimeModel)).contDiffOn
    (show MapsTo Prod.fst U O from fun _ h => h)
  have hV : ContDiffOn ℝ ∞ (Prod.snd : GeodesicState → SpaceTimeModel) U :=
    contDiff_snd.contDiffOn
  have h := hV.prodMk (((hΓ'.clm_apply hV).clm_apply hV).neg)
  apply h.congr
  intro q _
  rcases q with ⟨x,v⟩
  exact Prod.ext rfl (chartGamma_geodesic G x v)

end
end EMClassification
#print axioms EMClassification.horizon_written_spray_contDiffOn
