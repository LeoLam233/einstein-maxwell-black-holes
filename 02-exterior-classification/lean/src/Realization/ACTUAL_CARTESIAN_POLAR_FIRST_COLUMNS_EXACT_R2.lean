import TOD2_REALIZATION_ACTUAL_EUCLIDEAN_UNIT_DIRECTION_WEIGHTED_ALL_JETS_R2
import TOD2_REALIZATION_KN_ACTUAL_SHIFTED_CARTESIAN_RADIUS_HOMEOMORPH_R2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The derivatives of the actual exterior inverse polar coordinates
on all ordinary Cartesian directions, with no singular angular basis. -/
namespace EMClassification.ConverseGlue
open Set Function Filter KNConverse
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1710000

theorem original_actual_euclidean_radius_and_unit_direction_two_true_first_derivatives
    (x v:SpaceModel) (X:x≠0) :
    let n:=originalActualEuclideanDirection x
    let a:=spatialDot (WithLp.ofLp n) (WithLp.ofLp v)
    HasDerivAt (fun t:ℝ=>‖x+t • v‖) a 0∧
      HasDerivAt (fun t:ℝ=>originalActualEuclideanDirection (x+t • v))
        (‖x‖⁻¹ • (v-a • n)) 0 := by
  intro n a
  let q:=fun t:ℝ=>x+t • v
  have x0:0<‖x‖:=norm_pos_iff.mpr X
  have h (i:Ix3) : HasDerivAt (fun t:ℝ=>q t i) (v i) 0:=by
    have D := (((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (x i))
    simpa only [q,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,id_eq,one_mul] using D
  let b:=fun t:ℝ=>∑i:Ix3,(q t i)^2
  have b0 : b 0=‖x‖^2:=by
    simp only [b,q,zero_smul,add_zero,EuclideanSpace.real_norm_sq_eq]
  have db : HasDerivAt b (2*∑i:Ix3,x i*v i) 0:=by
    have D := HasDerivAt.fun_sum (u:=Finset.univ) (fun i (_:i∈Finset.univ)=>(h i).pow 2)
    simpa only [b,q,zero_smul,add_zero,Pi.pow_apply,show (2:ℕ)-1=1 by decide,pow_one,Nat.cast_ofNat,Finset.mul_sum,mul_assoc] using D
  have sq : (fun t:ℝ=>Real.sqrt (b t))=(fun t:ℝ=>‖q t‖):=by
    funext t
    rw [show b t=‖q t‖^2 from (EuclideanSpace.real_norm_sq_eq (q t)).symm,
      Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have A : a=(∑i:Ix3,x i*v i)/‖x‖:=by
    unfold a n originalActualEuclideanDirection spatialDot
    simp only [PiLp.smul_apply,smul_eq_mul,mul_assoc,←Finset.mul_sum,div_eq_mul_inv]
    ring
  have D : HasDerivAt (fun t:ℝ=>‖q t‖) a 0:=by
    simpa only [sq,b0,Real.sqrt_sq_eq_abs,abs_of_nonneg x0.le] using
      (db.sqrt (by rw [b0]; exact (sq_pos_of_pos x0).ne')).congr_deriv
        (by rw [A,b0,Real.sqrt_sq_eq_abs,abs_of_nonneg x0.le]; field_simp)
  refine ⟨D,?_⟩
  have Q : HasDerivAt q v 0:=by
    simpa only [q,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have R : ‖q 0‖≠0:=by simpa [q] using x0.ne'
  have E := (D.inv R).smul Q
  change HasDerivAt (fun t:ℝ=>‖q t‖⁻¹ • (q t)) _ 0
  refine E.congr_deriv ?_
  simp only [q,Pi.inv_apply,zero_smul,add_zero]
  change ‖x‖⁻¹ • v+(-a/‖x‖^2) • x=‖x‖⁻¹ • (v-a • n)
  rw [smul_sub,sub_eq_add_neg]
  congr 1
  unfold n originalActualEuclideanDirection
  rw [smul_smul,smul_smul,←neg_smul]
  congr 1
  field_simp [x0.ne']

theorem original_actual_euclidean_radius_and_unit_direction_true_Frechet_prices
    (x v:SpaceModel) (X:x≠0) :
    let n:=originalActualEuclideanDirection x
    let a:=spatialDot (WithLp.ofLp n) (WithLp.ofLp v)
    fderiv ℝ (fun y:SpaceModel=>‖y‖) x v=a∧
      fderiv ℝ originalActualEuclideanDirection x v=‖x‖⁻¹ • (v-a • n) := by
  intro n a
  obtain ⟨D,A⟩:=original_actual_euclidean_radius_and_unit_direction_two_true_first_derivatives x v X
  let q:=fun t:ℝ=>x+t • v
  have Q : HasDerivAt q v 0:=by
    simpa only [q,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have q0:x=q 0:=by simp [q]
  have N : DifferentiableAt ℝ (fun y:SpaceModel=>‖y‖) x:=
    (contDiffAt_norm ℝ X : ContDiffAt ℝ 1 (fun y:SpaceModel=>‖y‖) x).differentiableAt (by simp)
  have V : DifferentiableAt ℝ originalActualEuclideanDirection x:=
    ((actual_euclidean_unit_direction_smooth_on_punctured_space.contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds X))).differentiableAt (by simp)
  exact ⟨(N.hasFDerivAt.comp_hasDerivAt_of_eq 0 Q q0).unique D,
    (V.hasFDerivAt.comp_hasDerivAt_of_eq 0 Q q0).unique A⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_euclidean_radius_and_unit_direction_two_true_first_derivatives
#print axioms EMClassification.ConverseGlue.original_actual_euclidean_radius_and_unit_direction_true_Frechet_prices
