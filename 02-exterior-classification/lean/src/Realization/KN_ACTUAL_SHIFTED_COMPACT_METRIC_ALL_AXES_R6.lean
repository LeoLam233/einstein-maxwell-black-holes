import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SHIFTED_CARTESIAN_TRUE_COMPACT_METRIC_R7
import TOD2_REALIZATION_KN_ACTUAL_COMPACT_METRIC_MATRIX_R3

/-! Bilinear readout of the exact time, mixed and spatial blocks in
the actual shifted Cartesian frame on the full native BL exterior. -/
namespace EMClassification.KNConverse
open Set Function ConverseGlue
open scoped ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
local notation "E" => SpaceTimeModel

theorem kn_actual_shifted_Cartesian_spatial_projection_is_published (z:E) :
    knActualCartesianSpatialCL z=spatialOf z := by
  ext i
  rfl

theorem kn_actual_same_compact_bilinear_equals_exact_native_axes
    (P:Parameters) (q:ℝ) (n:Spatial) (D:knActualShiftedCompactDelta P q≠0) (i j:Ix4) :
    knActualCompactBilinear P q n (axisRead 0 (eAxis i)) (axisRead 0 (eAxis j))
      (WithLp.ofLp (knActualCartesianSpatialCL (eAxis i))) (WithLp.ofLp (knActualCartesianSpatialCL (eAxis j)))=
    knActualCompactMetricSlots P q n i j := by
  let u:=fun i:Ix3=>fun j:Ix3=>(if i=j then (1:ℝ) else 0)
  let L:=knActualCartesianSpatialCL
  have S : (WithLp.ofLp (L (eAxis 0)):Spatial)=0:=by
    funext i
    change (eAxis 0) i.succ=0
    simp [eAxis,Fin.succ_ne_zero]
  have T (i:Ix3) : WithLp.ofLp (L (eAxis i.succ))=u i := by
    funext a
    change (eAxis i.succ) a.succ=(if i=a then 1 else 0)
    simp [eAxis,eq_comm]
  have J (i:Ix3):knActualAxialCartesianRow n (u i)=actualAxisTangent n i:=by
    fin_cases i <;> simp [u,knActualAxialCartesianRow,actualAxisTangent]
  have N (i:Ix3):spatialDot n (u i)=n i:=by
    simp [spatialDot,u]
  have U (i j:Ix3):spatialDot (u i) (u j)=(if i=j then 1 else 0):=by
    simp [spatialDot,u]
  have B (i:Ix3):axisRead 0 (eAxis i.succ)=0:=by simp [axisRead,eAxis,Ne.symm (Fin.succ_ne_zero i)]
  have Z:axisRead 0 (eAxis 0)=1:=by simp [axisRead,eAxis]
  refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j
  · simp [knActualCompactBilinear,knActualCompactMetricSlots,L,S,Z,spatialDot,knActualAxialCartesianRow]
  · change knActualCompactBilinear P q n (axisRead 0 (eAxis 0)) (axisRead 0 (eAxis b.succ))
      (WithLp.ofLp (L (eAxis 0))) (WithLp.ofLp (L (eAxis b.succ)))=
        q^2*knActualShiftedCompactMixedQuadratic P q n b
    rw [S,T,Z,B]
    unfold knActualCompactBilinear
    dsimp only
    rw [J]
    simp [spatialDot,knActualAxialCartesianRow,knActualShiftedCompactMixedQuadratic]
    ring
  · change knActualCompactBilinear P q n (axisRead 0 (eAxis a.succ)) (axisRead 0 (eAxis 0))
      (WithLp.ofLp (L (eAxis a.succ))) (WithLp.ofLp (L (eAxis 0)))=
        q^2*knActualShiftedCompactMixedQuadratic P q n a
    rw [S,T,Z,B]
    unfold knActualCompactBilinear
    dsimp only
    rw [J]
    simp [spatialDot,knActualAxialCartesianRow,knActualShiftedCompactMixedQuadratic]
    ring
  · change knActualCompactBilinear P q n (axisRead 0 (eAxis a.succ)) (axisRead 0 (eAxis b.succ))
      (WithLp.ofLp (L (eAxis a.succ))) (WithLp.ofLp (L (eAxis b.succ)))=
        (if a=b then 1 else 0)+q*knActualShiftedCompactSpatialLinear P q n a b
    rw [T,T,B,B]
    unfold knActualCompactBilinear
    dsimp only
    rw [J,J,N,N,U]
    have A : knActualShiftedCompactSigma P q n/knActualShiftedCompactDelta P q-
        knActualShiftedCompactSigma P q n =
        q^2*(knActualShiftedCompactSigma P q n*(P.M^2-P.spin^2-P.charge^2)/knActualShiftedCompactDelta P q):=by
      field_simp [D]
      unfold knActualShiftedCompactDelta
      ring
    rw [A]
    unfold knActualShiftedCompactSpatialLinear
    dsimp only
    by_cases h:a=b
    · simp only [h,ite_true]
      unfold knActualShiftedCompactSigma
      ring
    · simp only [h,ite_false]
      ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_shifted_Cartesian_spatial_projection_is_published
#print axioms EMClassification.KNConverse.kn_actual_same_compact_bilinear_equals_exact_native_axes
