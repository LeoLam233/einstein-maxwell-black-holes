import TOD2_NORM_ACTUAL_PLANAR_CURL_DROPS_DB_HEIGHT_R5
import TOD2_NORM_ACTUAL_RADIAL_GAUGE_CURL_L2_R5
import TOD2_NORM_ACTUAL_ARBITRARY_HEIGHT_PLANE_WITH_SLOPE

/-! The cutoff-free, radial graph constructed from q
satisfies the intrinsic radial gauge for the same A
that enters the actual db identity. Its curl is the
same horizontal pullback derivative at w=0. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP
open scoped Matrix BigOperators ContDiff
noncomputable section
set_option maxRecDepth 4820
set_option maxHeartbeats 4300000
local notation "E" => SpaceModel
local notation "U" => NormTransverseCylinder
local notation "X" => NormPlane

def normActualPhysicalTiltOnPlane (q:E→Fin 2→ℝ) (Z:ℝ) (v:X→ℝ) (x:X) : X :=
  (normActualTransverseShiftOffPlane q Z v (0,x) 0,normActualTransverseShiftOffPlane q Z v (0,x) 1)

theorem norm_actual_real_radial_graph_gauge_read
    (q:E→Fin 2→ℝ) (Z:ℝ) (v:X→ℝ) (x:X)
    (gauge:x.1*(normActualRadialGraphOffset (normPhysicalQInPlanarCoordinates q) Z v x).1+
      x.2*(normActualRadialGraphOffset (normPhysicalQInPlanarCoordinates q) Z v x).2=0) :
    normDot x (normActualPhysicalTiltOnPlane q Z v x)=0 := by
  unfold normDot normActualPhysicalTiltOnPlane normActualTransverseShiftOffPlane
  unfold normActualRadialGraphOffset normPhysicalQInPlanarCoordinates at gauge
  have n : normPhysicalUnscaledTransverseCollar Z v ((0,x):U)=normOriginalPlanarPhysicalPoint x (Z+v x) := by
    simp [normPhysicalUnscaledTransverseCollar]
  rw [n]
  exact gauge

theorem norm_actual_real_planar_tilt_C1
    (q:E→Fin 2→ℝ) (Z:ℝ) (v:X→ℝ) (vr:ContDiff ℝ 2 v)
    (qr:∀x:X,∀i:Fin 2,ContDiffAt ℝ 1 (fun y=>q y i) (normPhysicalUnscaledTransverseCollar Z v (0,x))) :
    ContDiff ℝ 1 (normActualPhysicalTiltOnPlane q Z v) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let I : X→L[ℝ]U := ContinuousLinearMap.inr ℝ ℝ X
  let P := normPhysicalUnscaledTransverseCollar Z v
  have p : ContDiffAt ℝ 1 (P ∘ I) x :=
    ((norm_actual_physical_collar_map_is_C2 Z v (0,x) vr.contDiffAt).of_le (by decide)).comp x I.contDiff.contDiffAt
  have f (i:Fin 2) : ContDiffAt ℝ 1 (fun y=>normActualTransverseShiftOffPlane q Z v (0,y) i) x := by
    unfold normActualTransverseShiftOffPlane
    have e : ContDiffAt ℝ 1 (fun y:X=>q (P (I y)) i) x :=
      (show ContDiffAt ℝ 1 ((fun y:E=>q y i) ∘ (P ∘ I)) x from (qr x i).comp x p)
    exact (((vr.fderiv_right (m:=1) (by decide)).clm_apply contDiff_const).contDiffAt).add e
  exact (f 0).prodMk (f 1)

theorem norm_actual_planar_tilt_curl_intrinsic_reads_collar
    (q:E→Fin 2→ℝ) (Z:ℝ) (v:X→ℝ) (x:X)
    (vr:ContDiffAt ℝ 2 v x)
    (qr:∀i,DifferentiableAt ℝ (fun y=>q y i) (normPhysicalUnscaledTransverseCollar Z v (0,x))) :
    let A := normActualTransverseShiftOffPlane q Z v
    killingTailPlanarCurl (normActualPhysicalTiltOnPlane q Z v) x=
      (fderiv ℝ (fun y=>A y 1) (0,x)) (0,normTruePlanarEndpointAxis 0)-
      (fderiv ℝ (fun y=>A y 0) (0,x)) (0,normTruePlanarEndpointAxis 1) := by
  intro A
  let I : X→L[ℝ]U := ContinuousLinearMap.inr ℝ ℝ X
  have h (i:Fin 2) := ((norm_actual_transverse_A_and_Aw_same_q_axis q Z v (0,x) vr qr i).1.hasFDerivAt.comp x I.hasFDerivAt)
  have d := (h 0).prodMk (h 1)
  have w : fderiv ℝ (normActualPhysicalTiltOnPlane q Z v) x=_ := d.fderiv
  unfold killingTailPlanarCurl
  rw [w]
  rfl

end
end EMClassification
#print axioms EMClassification.norm_actual_real_radial_graph_gauge_read
#print axioms EMClassification.norm_actual_real_planar_tilt_C1
#print axioms EMClassification.norm_actual_planar_tilt_curl_intrinsic_reads_collar
