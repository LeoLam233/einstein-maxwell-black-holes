import TOD2_NORM_HARMONIC_ACTUAL_WHOLE_STATIONARY_CORRECTION_MAP_R3
import TOD2_NORM_HARMONIC_ACTUAL_WHOLE_CORRECTION_INVERSE_DOMAIN_R3

/-! The old and new radii in the same anchored harmonic coordinates
are comparable uniformly in stationary time; decay can therefore be
read in the true new Euclidean end, not only in the old input radius. -/
namespace EMClassification
open Set Filter Metric Function
open scoped ContDiff Topology NNReal
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_spatial_radius_comparison
    (u:Ix4→SpaceModel→ℝ) (U0:∀i,u i 0=0)
    (p:ℝ≥0) (M:LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement u))
    (x y:SpaceTimeModel) (XY:normActualRestWholeHarmonicCoordinates u y=x) :
    let L:=normOriginalRestDensitySpatialCL
    (1-(p:ℝ))*‖L y‖≤‖L x‖ ∧ ‖L x‖≤(1+(p:ℝ))*‖L y‖ ∧
      normHarmonicRadius (L x)≤(1+(p:ℝ))*normHarmonicRadius (L y) := by
  intro L
  let V:=normOriginalRestHarmonicSpatialDisplacement u
  have F : L y+V (L y)=L x := by
    rw [←norm_actual_rest_whole_harmonic_same_spatial_shear u y,XY]
  have O : V 0=0 := by simp [V,normOriginalRestHarmonicSpatialDisplacement,U0]
  have B : ‖V (L y)‖≤(p:ℝ)*‖L y‖ := by
    have Z := M.dist_le_mul (L y) 0
    change dist (V (L y)) (V 0)≤_ at Z
    simpa only [dist_eq_norm,O,sub_zero] using Z
  have B₀ : ‖L y‖≤‖L x‖+‖V (L y)‖ := by
    have Eq : L y=L x-V (L y) := eq_sub_of_add_eq F
    calc
      ‖L y‖=‖L x-V (L y)‖ := congrArg norm Eq
      _≤‖L x‖+‖V (L y)‖ := norm_sub_le _ _
  have B₁ : ‖L x‖≤‖L y‖+‖V (L y)‖ := by rw [←F]; exact norm_add_le _ _
  have L₀ : (1-(p:ℝ))*‖L y‖≤‖L x‖ := by nlinarith only [B,B₀]
  have L₁ : ‖L x‖≤(1+(p:ℝ))*‖L y‖ := by nlinarith only [B,B₁]
  refine ⟨L₀,L₁,?_⟩
  unfold normHarmonicRadius
  nlinarith only [L₁,p.property]

theorem norm_actual_harmonic_same_inverse_negative_power_transfer
    (u:Ix4→SpaceModel→ℝ) (U0:∀i,u i 0=0)
    (p:ℝ≥0) (M:LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement u))
    (x y:SpaceTimeModel) (XY:normActualRestWholeHarmonicCoordinates u y=x) (δ:ℝ) (δ0:0≤δ) :
    let L:=normOriginalRestDensitySpatialCL
    (normHarmonicRadius (L y))^(-δ)≤(1+(p:ℝ))^δ*(normHarmonicRadius (L x))^(-δ) := by
  intro L
  let M₀:=1+(p:ℝ)
  let a:=normHarmonicRadius (L x)
  let b:=normHarmonicRadius (L y)
  have Mpos : 0<M₀ := by positivity
  have apos : 0<a := norm_harmonic_radius_positive _
  have U : a≤M₀*b := (norm_actual_harmonic_spatial_radius_comparison u U0 p M x y XY).2.2
  have U' : a/M₀≤b := (div_le_iff₀ Mpos).mpr (by simpa only [mul_comm] using U)
  have h := Real.rpow_le_rpow_of_nonpos (div_pos apos Mpos) U' (neg_nonpos.mpr δ0)
  change b^(-δ)≤M₀^δ*a^(-δ)
  convert h using 1
  rw [Real.div_rpow apos.le Mpos.le,Real.rpow_neg Mpos.le,div_inv_eq_mul,mul_comm]

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_spatial_radius_comparison
#print axioms EMClassification.norm_actual_harmonic_same_inverse_negative_power_transfer
