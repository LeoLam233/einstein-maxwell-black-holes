import TOD2_REALIZATION_MP_ACTUAL_LAPLACE_ZERO_R4
import TOD4_HODGE_ALL_SLOT_COVARIANCE_R2
import Mathlib.Tactic.FinCases

/-! C30R MP source-free Maxwell density in the actual
Cartesian exterior. The derivative being canceled is the
true finite harmonic sum, not an assumed model equation. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3600000

def mpStaticNativeMetric (H : ℝ) : Tod4.FourMatrix :=
  Matrix.diagonal (Fin.cases (-(H^2)⁻¹) (fun _ : Fin 3=>H^2))

def mpStaticNativeInverse (H : ℝ) : Tod4.FourMatrix :=
  Matrix.diagonal (Fin.cases (-(H^2)) (fun _ : Fin 3=>(H^2)⁻¹))

def mpStaticGradientTwo (u : Fin 3→ℝ) : Tod4.FourMatrix :=
  Fin.cases (Fin.cases 0 (fun i=>-u i)) (fun i=>Fin.cases (u i) 0)

def mpStaticNativeFaraday (H : ℝ) (u : Fin 3→ℝ) : Tod4.FourMatrix :=
  (-(H^2)⁻¹) • mpStaticGradientTwo u

theorem norm_MP_static_metric_inverse (H : ℝ) (h : H≠0) :
    (mpStaticNativeMetric H)⁻¹=mpStaticNativeInverse H := by
  apply Matrix.inv_eq_left_inv
  unfold mpStaticNativeMetric mpStaticNativeInverse
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases e:i=j
  · subst j
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [h]
    · simp [h]
  · simp [e]

theorem norm_MP_static_actual_volume_density (H : ℝ) :
    Real.sqrt (-(mpStaticNativeMetric H).det)=H^2 := by
  by_cases h : H=0
  · simp [h,mpStaticNativeMetric,Matrix.det_diagonal,Fin.prod_univ_succ]
  have detVal : (mpStaticNativeMetric H).det= -(H^2)^2 := by
    simp [mpStaticNativeMetric,Matrix.det_diagonal,Fin.prod_univ_succ]
    field_simp [h]
  rw [detVal,neg_neg,Real.sqrt_sq (sq_nonneg H)]

def mpNativeWeightedRaised (H : ℝ) (u : Fin 3→ℝ) : Tod4.FourMatrix :=
  Real.sqrt (-(mpStaticNativeMetric H).det) •
  ((mpStaticNativeMetric H)⁻¹ * mpStaticNativeFaraday H u * ((mpStaticNativeMetric H)⁻¹)ᵀ)

theorem norm_MP_actual_raised_volume_density_is_dH (H : ℝ) (h : H≠0) (u : Fin 3→ℝ) :
    mpNativeWeightedRaised H u=mpStaticGradientTwo u := by
  unfold mpNativeWeightedRaised
  rw [norm_MP_static_actual_volume_density,norm_MP_static_metric_inverse H h]
  unfold mpStaticNativeInverse
  have sym (d:Fin 4→ℝ) : (Matrix.diagonal d)ᵀ=Matrix.diagonal d := by
    ext i j
    by_cases h:i=j
    · subst j
      rfl
    · simp [Matrix.transpose_apply,h,Ne.symm h]
  rw [sym]
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_mul,Matrix.mul_diagonal]
  refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j <;>
    simp [mpStaticNativeFaraday,mpStaticGradientTwo,Matrix.smul_apply,h]
  all_goals field_simp [h]

namespace MPCenters
variable {k : ℕ}

def actualMPNativeWeightedRaised (P : MPCenters k) (x : Spatial) : Tod4.FourMatrix :=
  mpNativeWeightedRaised (P.actualMPAmbientH x) (P.actualMPAmbientAxisGradient x)

theorem actualMPAmbientH_pos (P : MPCenters k) (x : Spatial) : 0<P.actualMPAmbientH x := by
  unfold actualMPAmbientH
  have P0 : 0≤∑i:Fin k,P.mass i/mpActualAmbientRadius (P.center i) x :=
    Finset.sum_nonneg (fun i _=>div_nonneg (P.mass_pos i).le (Real.sqrt_nonneg _))
  linarith only [P0]

theorem actualMP_real_Maxwell_weighted_cartesian_divergence_zero
    (P : MPCenters k) (x : P.Exterior) :
    ∃D : Fin 3→ℝ,
      (∀i:Fin 3,HasDerivAt
        (fun s:ℝ=>P.actualMPNativeWeightedRaised (x.val+s • mpPhysicalAxis i) i.succ 0)
        (D i) 0) ∧
      (∑i:Fin 3,D i)=0 ∧
      (∀i j:Fin 3,HasDerivAt
        (fun s:ℝ=>P.actualMPNativeWeightedRaised (x.val+s • mpPhysicalAxis i) i.succ j.succ)
        0 0) := by
  obtain ⟨D,d,sum⟩ := P.actualMPAmbientH_true_Laplacian_zero x
  have actual (y:Spatial) :
      P.actualMPNativeWeightedRaised y=mpStaticGradientTwo (P.actualMPAmbientAxisGradient y) :=
    norm_MP_actual_raised_volume_density_is_dH _ (P.actualMPAmbientH_pos y).ne' _
  refine ⟨D,?_,sum,?_⟩
  · intro i
    simp_rw [actual,mpStaticGradientTwo,Fin.cases_succ,Fin.cases_zero]
    exact d i
  · intro i j
    simp_rw [actual,mpStaticGradientTwo,Fin.cases_succ,Pi.zero_apply]
    exact hasDerivAt_const _ _

end MPCenters
end
end EMClassification
#print axioms EMClassification.norm_MP_static_metric_inverse
#print axioms EMClassification.norm_MP_actual_raised_volume_density_is_dH
#print axioms EMClassification.MPCenters.actualMP_real_Maxwell_weighted_cartesian_divergence_zero
