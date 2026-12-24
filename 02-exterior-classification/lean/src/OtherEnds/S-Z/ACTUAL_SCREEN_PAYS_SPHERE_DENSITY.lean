import TOD6_OTHER_END_ACTUAL_CUT_HIT_CARTESIAN_GRAM
import TOD6_OTHER_END_ACTUAL_HIT_PROJECTION_AREA_RECEIPT
import NULL_AREA_ACTUAL_LABEL_AREA_MONOTONE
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

/-- Compare the area of the actual projected Cartesian hit to the same
normal ray's original sphere measure, including zero terminal Jacobian. -/
theorem Shot.other_end_cartesian_screen_pays_same_sphere_density
    (h : E.Shot E.start s k f) (hs : H.GoodSphere R)
    (a : ActualEndUnitSphere) (z : LabelPlane)
    (hz : z ∈ (extChartAt LabelPlaneModel a).target)
    (ha : writtenSphereLabel a z = E.final.val)
    (B Q : SpaceModel →ₗ[ℝ] SpaceModel →ₗ[ℝ] ℝ)
    (hB : ∀ u v, B u v = B v u) (hQ : ∀ u v, Q u v = Q v u)
    (hBp : ∀ v ≠ 0, 0 < B v v) (hQp : ∀ v, 0 ≤ Q v v)
    (C : ℝ) (hC : 0 ≤ C) (hLe : ∀ v, Q v v ≤ C * B v v)
    (Xcoord : LabelPlane → SpaceModel)
    (hRead :
      otherEndGram2 B (fderiv ℝ Xcoord z (labelAxis 0)) (fderiv ℝ Xcoord z (labelAxis 1)) =
        canonicalPositionGram H R E.time s E.final
          (fderiv ℝ (writtenSphereLabel a) z (labelAxis 0))
          (fderiv ℝ (writtenSphereLabel a) z (labelAxis 1))) :
    Real.sqrt (otherEndGram2 Q (fderiv ℝ Xcoord z (labelAxis 0))
        (fderiv ℝ Xcoord z (labelAxis 1))) ≤ C * H.raySphereDensity (R:=R) a E.time z := by
  obtain ⟨hInit,hPos,_,_,hBound⟩ := h.actualLabelArea_monotone hs a z hz ha
  have hMem : s ∈ Icc (0:ℝ) s := ⟨h.flight.1,le_rfl⟩
  have hFinal := (hBound s hMem).2
  rw [←hInit]
  exact other_end_true_hit_projection_density_le_initial_sphere_density B Q hB hQ hBp hQp
    C _ _ hC hPos hLe _ _ hRead hFinal

end ClassificationInput.ActualSphereRay
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.other_end_cartesian_screen_pays_same_sphere_density

