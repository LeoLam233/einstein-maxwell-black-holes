import integration_tod3.SpinActualAnIndependentGenuineOrthonormalCollarFrameLiftsOnEachIntersectingNativeStar
import integration_tod3.SpinActualSpatialCollarFaceOverlap
import integration_tod3.SpinActualNativeMetricLocalExtension
import integration_tod3.RestActualSpatialSectionFrame

/-! Canonical normalization of a GL(3) reading into SO(3). The
factor determining the handedness is read from the same determinant.
The result commutes with every change of the actual physical SO frame. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function Tod4 SpinClifford PairedGeometry RestHarmonic
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000

def actualSpinOrientedAnnularNormalize (T:SpinRealMatrix):SpinRealMatrix:=
  T*actualPhysicalOrientedSpinFrame (restMassActualDetOrientation T.det) (T.transpose*T)

theorem actual_spin_the_true_annular_matrix_normalization_is_a_proper_orthogonal_matrix
    (T:SpinRealMatrix) (h:IsUnit T.det) :
    let R:=actualSpinOrientedAnnularNormalize T
    R.transpose*R=1 ∧ R.det=1 := by
  let g:=T.transpose*T
  let s:=restMassActualDetOrientation T.det
  let F:=actualPhysicalOrientedSpinFrame s g
  intro R
  have nz:T.det≠0:=isUnit_iff_ne_zero.mp h
  have ss:s*s=1:=rest_mass_actual_det_orientation_squared nz
  have sy:g.transpose=g:=by simp [g,Matrix.transpose_mul]
  have sym (i j:Ix3):g i j=g j i:=congrFun (congrFun sy.symm i) j
  have po (v:Tangent) (hv:v≠0):0<spinPhysicalQuadratic g v:=by
    simpa only [Matrix.mul_one,g] using actual_spatial_metric_pull_positive (1:SpinRealMatrix) T h actual_spin_identity_quadratic_pos v hv
  have c:=actual_same_metric_oriented_frame_pair s ss g sym po
  have ort:R.transpose*R=1:=by
    change (T*F).transpose*(T*F)=1
    rw [Matrix.transpose_mul]
    calc
      _=F.transpose*g*F:=by dsimp only [g];noncomm_ring
      _=1:=c.2.2.2.1
  have fd:0<(actualSpinFrame g).det:=actual_spin_native_dual_frame_det_positive g sym po
  have ps:0<T.det*s:=by
    dsimp [s,restMassActualDetOrientation]
    rw [←mul_div_assoc];exact div_pos (mul_self_pos.mpr nz) (abs_pos.mpr nz)
  have rd:0<R.det:=by
    change 0<(T*F).det
    rw [Matrix.det_mul,show F.det=(actualSpinFrame g).det*s from c.2.2.2.2.2]
    nlinarith only [mul_pos ps fd]
  have r:=congrArg Matrix.det ort
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at r
  exact ⟨ort,by nlinarith⟩

theorem actual_spin_normalization_commutes_with_the_actual_oriented_gauge_of_an_annular_frame
    (T V L:SpinRealMatrix) (left:V=L*T) (g:V.transpose*V=T.transpose*T) (s:V.det=T.det) :
    actualSpinOrientedAnnularNormalize V=L*actualSpinOrientedAnnularNormalize T := by
  unfold actualSpinOrientedAnnularNormalize
  rw [g,s,left,Matrix.mul_assoc]

theorem actual_spin_the_oriented_annular_normalization_is_smooth_at_every_invertible_physical_read
    (Ω:TopologicalSpace.Opens SpaceModel) (T:SpaceModel→SpinRealMatrix)
    (ts:∀i j,ContDiffOn ℝ ∞ (fun y=>T y i j) Ω)
    (reg:∀y∈(Ω:Set SpaceModel),IsUnit (T y).det) (i j:Ix3):
    ContDiffOn ℝ ∞ (fun y=>actualSpinOrientedAnnularNormalize (T y) i j) Ω := by
  let g:=fun y=>(T y).transpose*T y
  let s:=fun y=>restMassActualDetOrientation (T y).det
  let F:=fun y=>actualSpinFrame (g y)
  let D:=fun y=>actualSpinFrameOrientation (s y)
  have gm:∀a b,ContDiffOn ℝ ∞ (fun y=>g y a b) Ω:=
    actual_native_spin_matrix_product_smooth Ω _ T (fun a b=>ts b a) ts
  have sy (y:SpaceModel) (_:y∈(Ω:Set SpaceModel)) (a b:Ix3):g y a b=g y b a:=by
    have e:(g y).transpose=g y:=by simp [g,Matrix.transpose_mul]
    exact congrFun (congrFun e.symm a) b
  have po (y:SpaceModel) (hy:y∈(Ω:Set SpaceModel)) (v:Tangent) (hv:v≠0):0<spinPhysicalQuadratic (g y) v:=by
    simpa only [Matrix.mul_one,g] using actual_spatial_metric_pull_positive (1:SpinRealMatrix) (T y) (reg y hy) actual_spin_identity_quadratic_pos v hv
  have fs:∀a b,ContDiffOn ℝ ∞ (fun y=>F y a b) Ω:=(actual_native_spin_frames_smooth Ω g gm sy po).2
  have ds (a b:Ix3):ContDiffOn ℝ ∞ (fun y=>D y a b) Ω:=by
    intro y hy
    have d:=actual_spin_real_matrix_det_smooth T y (fun c k=>(ts c k y hy).contDiffAt (Ω.isOpen.mem_nhds hy))
    have loc:=rest_mass_actual_det_orientation_locally_constant (fun x=>(T x).det) y d.continuousAt (isUnit_iff_ne_zero.mp (reg y hy))
    have eq:(fun x=>D x a b)=ᶠ[𝓝 y] (fun _=>D y a b):=loc.mono (fun x hx=>congrArg (fun u=>actualSpinFrameOrientation u a b) hx)
    exact (contDiffAt_const.congr_of_eventuallyEq eq).contDiffWithinAt
  exact actual_native_spin_matrix_product_smooth Ω T (fun y=>F y*D y) ts (actual_native_spin_matrix_product_smooth Ω F D fs ds) i j

#print axioms actual_spin_the_true_annular_matrix_normalization_is_a_proper_orthogonal_matrix
#print axioms actual_spin_the_oriented_annular_normalization_is_smooth_at_every_invertible_physical_read
end
end EMClassification.Tod3.SpinObstruction