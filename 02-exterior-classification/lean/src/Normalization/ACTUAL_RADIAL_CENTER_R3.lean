import TOD2_NORM_NULL_MULTIPLIER_R3
import TOD2_NORM_ACTUAL_POLAR_TWIST_FLUX_R4
import Mathlib.Analysis.Calculus.DSlope

/-! The genuine radial multiplier at the origin. Its divided
difference has the value prescribed by differentiation, so the
vector field itself is the C30R multiplier at every point,
with no boundary term at the center. -/
namespace EMClassification
open Set Filter Function Asymptotics
open scoped Topology
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1950000

def normNullEuclideanSquare (x : NormPlane) : ℝ := x.1^2+x.2^2

def normActualRadialCoefficient (Z δ : ℝ) : ℝ→ℝ :=
  dslope (normNullRadialProfile Z δ) 0

def normActualRadialVector (Z δ : ℝ) (x : NormPlane) : NormPlane :=
  normActualRadialCoefficient Z δ (normNullEuclideanSquare x) • x

theorem norm_actual_radial_center_coefficient (Z δ : ℝ) (hZ : 0<Z) :
    normActualRadialCoefficient Z δ 0=δ/(2*Z^2) := by
  have d := (norm_null_radial_profile_derivative (u:=0) (δ:=δ) hZ le_rfl).deriv
  simpa only [normActualRadialCoefficient,dslope_same,zero_div,add_zero,Real.one_rpow,mul_one] using d

theorem norm_actual_radial_coefficient_eq_offzero (Z δ u : ℝ) (hu : u≠0) :
    normActualRadialCoefficient Z δ u=normNullRadialCoefficient Z δ u := by
  have H := sub_smul_dslope (normNullRadialProfile Z δ) 0 u
  have z : normNullRadialProfile Z δ 0=0 := by
    simp only [normNullRadialProfile,zero_div,add_zero,Real.one_rpow,sub_self]
  rw [sub_zero,smul_eq_mul,z,sub_zero] at H
  exact (eq_div_iff hu).2 ((mul_comm _ _).trans H)

theorem norm_actual_radial_vector_is_polar_multiplier (Z δ : ℝ) (x : NormPlane) :
    normActualRadialVector Z δ x=
      normPlanarTwistRadial (fun r=>normNullRadialProfile Z δ (r^2)) x := by
  by_cases hx : x=0
  · subst x
    simp only [normActualRadialVector,normPlanarTwistRadial,smul_zero]
  have u0 : 0≤normNullEuclideanSquare x := by unfold normNullEuclideanSquare; positivity
  have u : normNullEuclideanSquare x≠0 := by
    intro q
    apply hx
    have a : x.1=0 := by
      have p : x.1^2+x.2^2=0 := q
      nlinarith only [sq_nonneg x.2,p]
    have b : x.2=0 := by
      have p : x.1^2+x.2^2=0 := q
      nlinarith only [sq_nonneg x.1,p]
    exact Prod.ext a b
  have r : normOriginalPlanarRadius x^2=normNullEuclideanSquare x := Real.sq_sqrt u0
  unfold normActualRadialVector normPlanarTwistRadial
  change _=(normNullRadialProfile Z δ (normOriginalPlanarRadius x^2)/(normOriginalPlanarRadius x)^2) • x
  rw [r,norm_actual_radial_coefficient_eq_offzero Z δ _ u]
  rfl

theorem norm_actual_radial_vector_hasFDerivAt_origin (Z δ : ℝ) (hZ : 0<Z) :
    HasFDerivAt (normActualRadialVector Z δ)
      ((δ/(2*Z^2)) • ContinuousLinearMap.id ℝ NormPlane) (0:NormPlane) := by
  let a := normActualRadialCoefficient Z δ
  let S := normNullEuclideanSquare
  have z : S 0=0 := by simp [S,normNullEuclideanSquare]
  have cS : Continuous S := by
    unfold S normNullEuclideanSquare
    fun_prop
  have aC : ContinuousAt a 0 := continuousAt_dslope_same.2
    ((norm_null_radial_profile_derivative (u:=0) (δ:=δ) hZ le_rfl).differentiableAt)
  have aS : ContinuousAt (a∘S) 0 := aC.comp_of_eq cS.continuousAt z
  have T : Tendsto (fun x:NormPlane=>a (S x)-a 0) (𝓝 0) (𝓝 0) := by
    have H := aS.sub continuousAt_const (f:=a∘S) (g:=fun _=>a 0)
    have T₀ := H.tendsto
    have E : (a∘S)-(fun _:NormPlane=>a 0)=(fun x:NormPlane=>a (S x)-a 0) :=
      funext (fun _=>rfl)
    rw [E] at T₀
    simpa only [z,sub_self] using T₀
  rw [←norm_actual_radial_center_coefficient Z δ hZ,hasFDerivAt_iff_isLittleO]
  refine isLittleO_iff.2 (fun ε hε=>?_ )
  filter_upwards [Metric.tendsto_nhds.mp T ε hε] with x h
  rw [Real.dist_eq,sub_zero] at h
  change ‖a (S x) • x-a (S 0) • (0:NormPlane)-a 0 • (x-0)‖ ≤ ε*‖x-0‖
  rw [smul_zero,sub_zero,sub_zero,←sub_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h.le (norm_nonneg _)

end
end EMClassification
#print axioms EMClassification.norm_actual_radial_center_coefficient
#print axioms EMClassification.norm_actual_radial_vector_is_polar_multiplier
#print axioms EMClassification.norm_actual_radial_vector_hasFDerivAt_origin

