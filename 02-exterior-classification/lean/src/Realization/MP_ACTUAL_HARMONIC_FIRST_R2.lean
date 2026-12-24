import TOD2_REALIZATION_MP_SIGNED_REGULAR_FACTOR_R2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The literal multicentre MP H in MODEL_FOUNDATION_R3.
The delivered dH components agree with the true derivatives
of the finite Coulomb sum on its original exterior. -/
namespace EMClassification
open Set Filter Function
open scoped BigOperators
noncomputable section
set_option maxRecDepth 4220
set_option maxHeartbeats 1850000

def mpActualAmbientRadius (c x : Spatial) : ℝ :=
  Real.sqrt (spatialDot (x-c) (x-c))

theorem norm_MP_ambient_radius_scalar_line_derivative
    (c x v : Spatial) (away : x≠c) :
    HasDerivAt (fun t:ℝ=>mpActualAmbientRadius c (x+t • v))
      (spatialDot (x-c) v/mpActualAmbientRadius c x) 0 := by
  let a := x-c
  let f := fun t:ℝ=>spatialDot (x+t • v-c) (x+t • v-c)
  have hc (i : Fin 3) : HasDerivAt (fun t:ℝ=>x i+t*v i-c i) (v i) 0 := by
    simpa only [one_mul,id_eq] using (((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (x i)).sub_const (c i)
  have H (i : Fin 3) : HasDerivAt (fun t:ℝ=>(x i+t*v i-c i)*(x i+t*v i-c i))
      (2*(a i*v i)) 0 := by
    have q := (hc i).mul (hc i)
    apply q.congr_deriv
    simp [a,sub_mul]
    ring
  have F : HasDerivAt f (2*spatialDot a v) 0 := by
    change HasDerivAt (fun t:ℝ=>∑i:Fin 3,(x i+t*v i-c i)*(x i+t*v i-c i))
      (2*spatialDot a v) 0
    unfold spatialDot
    rw [Finset.mul_sum]
    exact HasDerivAt.fun_sum (fun i _=>H i)
  have h0 : f 0=spatialDot a a := by simp [f,a]
  have hp : 0<f 0 := h0.symm ▸ norm_mp_spatial_dot_self_pos _ (sub_ne_zero.mpr away)
  have q := F.sqrt hp.ne'
  apply q.congr_deriv
  rw [h0]
  change (2*spatialDot a v)/(2*Real.sqrt (spatialDot a a))=
    spatialDot a v/Real.sqrt (spatialDot a a)
  field_simp [Real.sqrt_pos.mpr (norm_mp_spatial_dot_self_pos _ (sub_ne_zero.mpr away)) |>.ne']

theorem norm_MP_coulomb_potential_scalar_line_derivative
    (m : ℝ) (c x v : Spatial) (away : x≠c) :
    HasDerivAt (fun t:ℝ=>m/mpActualAmbientRadius c (x+t • v))
      (-(m*spatialDot (x-c) v/(mpActualAmbientRadius c x)^3)) 0 := by
  have H := norm_MP_ambient_radius_scalar_line_derivative c x v away
  have B : mpActualAmbientRadius c x≠0 := (Real.sqrt_pos.mpr
    (norm_mp_spatial_dot_self_pos _ (sub_ne_zero.mpr away))).ne'
  have hVals : mpActualAmbientRadius c (x+(0:ℝ) • v)=mpActualAmbientRadius c x := by simp
  have P := (hasDerivAt_const (0:ℝ) m).div H (hVals.symm ▸ B)
  apply P.congr_deriv
  rw [hVals]
  field_simp [B]
  ring

namespace MPCenters
variable {k : ℕ}

def actualMPAmbientH (P : MPCenters k) (x : Spatial) : ℝ :=
  1+∑j:Fin k,P.mass j/mpActualAmbientRadius (P.center j) x

theorem actualMPAmbientH_is_original_H (P : MPCenters k) (x : P.Exterior) :
    P.actualMPAmbientH x.val=P.H x := rfl

theorem actualMPAmbientH_true_line_first (P : MPCenters k) (x : P.Exterior) (v : Spatial) :
    HasDerivAt (fun t:ℝ=>P.actualMPAmbientH (x.val+t • v)) (P.dH x v) 0 := by
  have C (i : Fin k) := norm_MP_coulomb_potential_scalar_line_derivative (P.mass i) (P.center i)
    x.val v (x.property i)
  have S : HasDerivAt (fun t:ℝ=>∑i:Fin k,P.mass i/mpActualAmbientRadius (P.center i) (x.val+t • v))
      (∑i:Fin k,-(P.mass i*spatialDot (x.val-P.center i) v/(mpActualAmbientRadius (P.center i) x.val)^3))
      0 := HasDerivAt.fun_sum (fun i _=>C i)
  have R := S.const_add 1
  unfold actualMPAmbientH dH
  rw [Finset.sum_neg_distrib] at R
  exact R

end MPCenters
end
end EMClassification
#print axioms EMClassification.norm_MP_ambient_radius_scalar_line_derivative
#print axioms EMClassification.MPCenters.actualMPAmbientH_true_line_first

