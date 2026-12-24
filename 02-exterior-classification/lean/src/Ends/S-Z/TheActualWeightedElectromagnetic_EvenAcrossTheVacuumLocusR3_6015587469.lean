import C30RSeatEndsTheSameVanishingMaxwellDefectOfAnActualDegenerateHorizonMakesItsOriginalWeightedChargeConstantAndItsNativeElectromagneticFluxExactR2
import C30RSeatEndsTheIntrinsicAngularVorticityAndNativeFieldComponentsOnTheSameZeroSectionAreTheTrueTwoScreenRowsOfTheFourDimensionalGaussianR3

open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.StationaryTransform Tod3.ChartCovariance Tod3.StationaryPrimitive Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)

/-- Only a two-dimensional germ on the original axis is equated. The two
functions may differ at every point with nonzero physical radius. -/
theorem the_same_actual_angular_zero_section_identifies_both_tangential_derivatives_from_its_own_equal_germ
 (f g:E→ℝ)(y:Y)(df:DifferentiableAt ℝ f (chargedGaussianAngleInjection y))
 (dg:DifferentiableAt ℝ g (chargedGaussianAngleInjection y))
 (h:(f ∘ chargedGaussianAngleInjection)=ᶠ[𝓝 y](g ∘ chargedGaussianAngleInjection))(k:Fin 2):
 originalNHNativeAngularDerivative k f (chargedGaussianAngleInjection y)=originalNHNativeAngularDerivative k g (chargedGaussianAngleInjection y):=by
 rw [←the_derivative_of_the_actual_restricted_scalar_in_each_angular_basis_is_exactly_the_same_four_dimensional_gaussian_derivative f y df k,
   ←the_derivative_of_the_actual_restricted_scalar_in_each_angular_basis_is_exactly_the_same_four_dimensional_gaussian_derivative g y dg k]
 exact DFunLike.congr_fun (h.fderiv_eq (𝕜:=ℝ)) _

/-- On its own open room, B=0 makes the curl flux exactly d(UV).
The electromagnetic work is zero pointwise without a charged/noncharged
case split and without any positivity assumption on the Maxwell field. -/
theorem the_actual_charged_energy_times_the_material_derivative_of_the_original_positive_density_vanishes_everywhere_on_its_own_screen_from_the_same_zero_Maxwell_rows
 {O:Set E}(A:ActualSmoothNHWrittenData O)(op:IsOpen O)
 (Γ:E→ℝ)(gs:ContDiffOn ℝ ∞ Γ O)(B:Set Y)(bo:IsOpen B)
 (within:MapsTo chargedGaussianAngleInjection B O)
 (gp:∀y∈B,0<Γ (chargedGaussianAngleInjection y))
 (em:∀y∈B,EinsteinMaxwellAt A.metric A.field (chargedGaussianAngleInjection y)):
 let L:=chargedGaussianAngleInjection
 let D:=originalNHNativeAngularDerivative
 let ρ:=actualNHScreenDensity A.a A.b A.c
 let β:=actualNHScreenPhysicalMagnetism A.a A.b A.c A.ζ
 let P:=actualNHScreenElectromagneticPotential A.ψ A.a A.b A.c A.ζ
 let U:=fun z=>Γ z*A.ψ z;let V:=fun z=>Γ z*β z
 let W:=fun (i:Fin 2) z=>D i Γ z+Γ z*actualNHScreenOneForm A.h₁ A.h₂ i z
 let v:=originalNHNativeRaised A W
 let j:=fun (i:Fin 2) z=>ρ z*v i z
 let defB:=fun x=>(fun i=>D i V x)-U x • (originalMaterialScreenStarLinear A.a A.b A.c x ((Γ x)⁻¹ • (fun i=>W i x)))
 (∀y∈B,∀k,defB (L y) k=0)→
 (∀y∈B,(∑k:Fin 2,D k (j k) (L y))=0)→
 ∀y∈B,P (L y)*(∑k:Fin 2,v k (L y)*D k Γ (L y))=0:=by
 intro L D ρ β P U V W v j defB zero divj
 let φ:=fun z=>U z*V z
 let f:=fun z=>Γ z*P z
 let m₁:=fun z=>(2:ℝ)*U z*D 1 V z-f z*j 0 z
 let m₀:=fun z=>(2:ℝ)*U z*D 0 V z+f z*j 1 z
 have regU:ContDiffOn ℝ ∞ U O:=gs.mul A.ψC
 have regV:ContDiffOn ℝ ∞ V O:=gs.mul A.screen_magnetic_scalar_smooth
 have regf:ContDiffOn ℝ ∞ f O:=gs.mul ((A.ψC.pow 2).add (A.screen_magnetic_scalar_smooth.pow 2))
 have regφ:ContDiffOn ℝ ∞ φ O:=regU.mul regV
 have dp(k:Fin 2):ContDiffOn ℝ ∞ (D k φ) O:=actual_chartPartial_smoothCoefficients _ O op regφ (actualNHScreenIx k)
 have regd(k:Fin 2):ContDiffOn ℝ ∞ (D k V) O:=actual_chartPartial_smoothCoefficients _ O op regV (actualNHScreenIx k)
 have regW(k:Fin 2):ContDiffOn ℝ ∞ (W k) O:=(actual_chartPartial_smoothCoefficients Γ O op gs (actualNHScreenIx k)).add (gs.mul (A.screen_h_smooth k))
 have axis(y:Y):axisRead 1 (L y)=0:=by simp [L,chargedGaussianAngleInjection,axisRead,eAxis]
 have id(y:Y)(hy:y∈B):m₁ (L y)=D 1 φ (L y) ∧ m₀ (L y)=D 0 φ (L y):=by
   have old:=the_zero_original_Maxwell_defect_makes_the_weighted_charge_stationary_and_the_real_electromagnetic_current_the_derivative_of_its_two_weighted_potentials A op Γ gs (L y) (within hy) (axis y) (gp _ hy) (em y hy).1 (em y hy).2.2 (zero y hy)
   exact old.2.2.2.2
 intro y hy
 let x:=L y
 have hx:x∈O:=within hy
 have sm{g:E→ℝ}(smooth:ContDiffOn ℝ ∞ g O):DifferentiableAt ℝ g x:=(smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have vd:= (the_true_measured_divergence_of_an_original_raised_screen_one_form_is_its_own_unweighted_coordinate_flux A op x hx W (fun k=>sm (regW k))).1
 have jd(k:Fin 2):DifferentiableAt ℝ (j k) x:=(sm A.screen_volume_smooth).mul (vd k)
 have dm₁:DifferentiableAt ℝ m₁ x:=(((differentiableAt_const (2:ℝ)).mul (sm regU)).mul (sm (regd 1))).sub ((sm regf).mul (jd 0))
 have dm₀:DifferentiableAt ℝ m₀ x:=(((differentiableAt_const (2:ℝ)).mul (sm regU)).mul (sm (regd 0))).add ((sm regf).mul (jd 1))
 have m1: D 0 m₁ x=D 0 (D 1 φ) x:=
   the_same_actual_angular_zero_section_identifies_both_tangential_derivatives_from_its_own_equal_germ m₁ (D 1 φ) y dm₁ (sm (dp 1)) (by filter_upwards [bo.mem_nhds hy] with z hz;exact (id z hz).1) 0
 have m0:D 1 m₀ x=D 1 (D 0 φ) x:=
   the_same_actual_angular_zero_section_identifies_both_tangential_derivatives_from_its_own_equal_germ m₀ (D 0 φ) y dm₀ (sm (dp 0)) (by filter_upwards [bo.mem_nhds hy] with z hz;exact (id z hz).2) 1
 have mixed:D 0 (D 1 φ) x=D 1 (D 0 φ) x:=
   EMClassification.Tod3.RestHarmonic.rest_scalar_second_derivatives_commute _ x ((regφ.contDiffAt (op.mem_nhds hx)).of_le (by simp)) _ _
 have curl:=the_genuine_old_charged_angular_metric_and_its_actual_two_weighted_maxwell_potentials_pay_the_whole_physical_curl_with_the_same_drift_work_and_its_true_error_energy A op Γ gs x hx (axis y) (gp _ hy) (em y hy).1 (em y hy).2.2 (divj y hy)
 change D 0 m₁ x-D 1 m₀ x=ρ x*(P x*(∑k:Fin 2,v k x*D k Γ x)-2*(∑i:Fin 2,∑k:Fin 2,actualNHScreenInverse A.a A.b A.c x i k*defB x i*defB x k)) at curl
 have z:∀k,defB x k=0:=zero y hy
 rw [m1,m0,mixed,sub_self] at curl
 simp only [z,mul_zero,Finset.sum_const_zero,sub_zero] at curl
 exact (mul_eq_zero.mp curl.symm).resolve_left (Real.sqrt_pos.mpr (A.positive x hx)).ne'
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_actual_angular_zero_section_identifies_both_tangential_derivatives_from_its_own_equal_germ
#print axioms EMClassification.C30RSeatEnds.the_actual_charged_energy_times_the_material_derivative_of_the_original_positive_density_vanishes_everywhere_on_its_own_screen_from_the_same_zero_Maxwell_rows
