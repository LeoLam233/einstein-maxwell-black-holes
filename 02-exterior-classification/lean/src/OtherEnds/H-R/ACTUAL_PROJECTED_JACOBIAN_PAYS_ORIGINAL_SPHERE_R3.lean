import TOD6_OTHER_END_ACTUAL_PLANE_PAIR_R2
import TOD6_OTHER_END_ACTUAL_PLANE_CLM_DET_GRAM
import TOD6_OTHER_END_ACTUAL_SCREEN_PAYS_SPHERE_DENSITY
import NULL_AREA_SPHERE_DENSITY_CHANGE_R2
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput.ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {R : ℝ} {hR : H.R < R} {E : H.ActualSphereRay x₀ hR}
  {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}

theorem Shot.other_end_actual_projected_jacobian_pays_twice_original_sphere_density
    (h : E.Shot E.start s k f) (hs : H.GoodSphere R)
    (a : ActualEndUnitSphere) (z : LabelPlane)
    (hz : z ∈ (extChartAt LabelPlaneModel a).target)
    (ha : writtenSphereLabel a z = E.final.val)
    (B : SpaceModel →ₗ[ℝ] SpaceModel →ₗ[ℝ] ℝ)
    (hB : ∀ u v, B u v = B v u) (hLow : ∀ v, ‖v‖^2/2 ≤ B v v)
    (P : SpaceModel →L[ℝ] LabelPlane) (hP : ∀ v, ‖P v‖ ≤ ‖v‖)
    (X : LabelPlane → SpaceModel) (hX : DifferentiableAt ℝ X z)
    (hRead :
      otherEndGram2 B (fderiv ℝ X z (labelAxis 0)) (fderiv ℝ X z (labelAxis 1)) =
        canonicalPositionGram H R E.time s E.final
          (fderiv ℝ (writtenSphereLabel a) z (labelAxis 0))
          (fderiv ℝ (writtenSphereLabel a) z (labelAxis 1))) :
    |(fderiv ℝ (P ∘ X) z).det| ≤ 2 * H.raySphereDensity (R:=R) a E.time z := by
  let Q := otherEndPlanePair P.toLinearMap
  have hQ : ∀ u v, Q u v = Q v u := other_end_plane_pair_symm _
  have hQp (v : SpaceModel) : 0 ≤ Q v v := by
    rw [show Q v v = ‖P v‖^2 from other_end_plane_pair_diag _ v]
    exact sq_nonneg _
  have hBp (v : SpaceModel) (hv : v ≠ 0) : 0 < B v v :=
    (half_pos (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hLow v)
  have hLe (v : SpaceModel) : Q v v ≤ 2 * B v v := by
    rw [show Q v v = ‖P v‖^2 from other_end_plane_pair_diag _ v]
    have hn := pow_le_pow_left₀ (norm_nonneg _) (hP v) 2
    linarith [hLow v]
  have hPrice := h.other_end_cartesian_screen_pays_same_sphere_density hs a z hz ha
    B Q hB hQ hBp hQp 2 (by norm_num) hLe X hRead
  have hd := P.hasFDerivAt.comp z hX.hasFDerivAt
  rw [hd.fderiv,other_end_true_plane_CLM_det_is_screen_gram]
  simp only [labelAxis_repr] at hPrice
  change Real.sqrt
    (((P (fderiv ℝ X z ((EuclideanSpace.basisFun (Fin 2) ℝ) 0))) 0 ^ 2 +
        (P (fderiv ℝ X z ((EuclideanSpace.basisFun (Fin 2) ℝ) 0))) 1 ^ 2) *
     ((P (fderiv ℝ X z ((EuclideanSpace.basisFun (Fin 2) ℝ) 1))) 0 ^ 2 +
        (P (fderiv ℝ X z ((EuclideanSpace.basisFun (Fin 2) ℝ) 1))) 1 ^ 2) -
      _) ≤ _
  have hQP (u v : SpaceModel) : Q u v = (P u) 0 * (P v) 0 + (P u) 1 * (P v) 1 := rfl
  simp only [otherEndGram2,hQP,pow_two] at hPrice
  simpa only [ContinuousLinearMap.comp_apply,pow_two] using hPrice

end ClassificationInput.ActualSphereRay
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.other_end_actual_projected_jacobian_pays_twice_original_sphere_density

