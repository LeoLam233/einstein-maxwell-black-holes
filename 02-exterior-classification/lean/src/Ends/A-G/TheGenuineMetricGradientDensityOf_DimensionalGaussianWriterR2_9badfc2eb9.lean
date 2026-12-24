import C30RSeatEndsTheIntrinsicAngularVorticityAndNativeFieldComponentsOnTheSameZeroSectionAreTheTrueTwoScreenRowsOfTheFourDimensionalGaussianR3
import C30RSeatEndsTheActualMeasuredHorizonCarriesTheIntrinsicGradientOfEverySmoothScalarAndAppliesCompactStokesToAnyOneOfItsPhysicalTangentCurrents
open Set Function Filter Matrix
open scoped Topology Manifold BigOperators ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "D" => originalNHNativeAngularDerivative

/-- The same two genuine screen directions are used before and after
restriction. It suffices to know the scalar on the angular zero section,
not to prescribe its extension on a spacetime neighbourhood. -/
theorem the_divergence_of_the_genuine_angular_gradient_density_can_be_read_from_any_smooth_original_gaussian_scalar_agreeing_on_that_same_zero_section
 {U:Set E}(A:ActualSmoothNHWrittenData U)(op:IsOpen U)(B:Set Y)(bo:IsOpen B)
 (axis:MapsTo chargedGaussianAngleInjection B U)(f:E→ℝ)(fs:ContDiffOn ℝ ∞ f U)
 (g:Y→ℝ)(read:∀y∈B,g y=f (chargedGaussianAngleInjection y)):
 let L:=chargedGaussianAngleInjection
 let b:=trueChargedAngularBasis
 let ρ:=actualNHScreenDensity A.a A.b A.c
 let k:=fun i j (z:E)=>ρ z*actualNHScreenInverse A.a A.b A.c z i j
 let R:=fun (i:Fin 2) z=>k i 0 z*D 0 f z+k i 1 z*D 1 f z
 let v:=nativeMetricDensityGradient A g
 let m:=fun (i:Fin 2)(y:Y)=>ρ (L y)*(if i=0 then (v y).1 else (v y).2)
 ∀y∈B,(∑i:Fin 2,fderiv ℝ (m i) y (b i))=D 0 (R 0) (L y)+D 1 (R 1) (L y):=by
 intro L b ρ k R v m
 let p:=fun i=>D i f
 let h:=fun i j (z:E)=>actualNHScreenInverse A.a A.b A.c z i j
 have ps(i:Fin 2):ContDiffOn ℝ ∞ (p i) U:=actual_chartPartial_smoothCoefficients f U op fs (actualNHScreenIx i)
 have ks(i j:Fin 2):ContDiffOn ℝ ∞ (k i j) U:=A.screen_volume_smooth.mul (A.screen_inverse_entries_smooth i j)
 have rs(i:Fin 2):ContDiffOn ℝ ∞ (R i) U:=((ks i 0).mul (ps 0)).add ((ks i 1).mul (ps 1))
 have isRead(i:Fin 2)(y:Y)(hy:y∈B):m i y=R i (L y):=by
   have eq:g=ᶠ[𝓝 y] (f ∘ (L:Y→E)):=by filter_upwards [bo.mem_nhds hy] with z hz;exact read z hz
   have base(a:Fin 2):fderiv ℝ g y (b a)=p a (L y):=by
     rw [eq.fderiv_eq (𝕜:=ℝ)]
     exact the_derivative_of_the_actual_restricted_scalar_in_each_angular_basis_is_exactly_the_same_four_dimensional_gaussian_derivative f y ((fs.contDiffAt (op.mem_nhds (axis hy))).differentiableAt (by simp)) a
   have dual : v y=(originalNHNativeRaised A p 0 (L y),originalNHNativeRaised A p 1 (L y)):=
     (the_sharp_and_the_norm_on_the_actual_restricted_screen_are_the_two_original_four_dimensional_screen_components_and_its_contraction A y (fderiv ℝ g y) p base).1
   fin_cases i
   · change ρ (L y)*(v y).1=ρ (L y)*h 0 0 (L y)*p 0 (L y)+ρ (L y)*h 0 1 (L y)*p 1 (L y)
     rw [dual];change ρ (L y)*(∑j:Fin 2,h 0 j (L y)*p j (L y))=_;rw [Fin.sum_univ_two];ring
   · change ρ (L y)*(v y).2=ρ (L y)*h 1 0 (L y)*p 0 (L y)+ρ (L y)*h 1 1 (L y)*p 1 (L y)
     rw [dual];change ρ (L y)*(∑j:Fin 2,h 1 j (L y)*p j (L y))=_;rw [Fin.sum_univ_two];ring
 intro y hy
 have deriv(i:Fin 2):fderiv ℝ (m i) y (b i)=D i (R i) (L y):=by
   have loc:m i=ᶠ[𝓝 y] ((R i) ∘ (L:Y→E)):=by filter_upwards [bo.mem_nhds hy] with z hz;exact isRead i z hz
   rw [loc.fderiv_eq (𝕜:=ℝ)]
   exact the_derivative_of_the_actual_restricted_scalar_in_each_angular_basis_is_exactly_the_same_four_dimensional_gaussian_derivative (R i) y (((rs i).contDiffAt (op.mem_nhds (axis hy))).differentiableAt (by simp)) i
 rw [Fin.sum_univ_two,deriv 0,deriv 1]

/-- The globally defined scalar WΓ can in particular be read in the same
Gaussian with covariant components dΓ+Γh and the actual physical inverse. -/
theorem differentiating_the_actual_angular_density_in_its_own_native_drift_is_the_literal_old_raised_covector_applied_to_that_same_density_on_the_zero_section
 {U:Set E}(A:ActualSmoothNHWrittenData U)(B:Set Y)(bo:IsOpen B)
 (g:Y→ℝ)(gs:ContDiffOn ℝ ∞ g B):
 let L:=chargedGaussianAngleInjection
 let P:=chargedGaussianAngleProjection
 let Γ:=g ∘ P
 let p:=fun i=>D i Γ
 let w:=fun i (z:E)=>p i z+Γ z*actualNHScreenOneForm A.h₁ A.h₂ i z
 let v:=originalNHNativeRaised A w
 ∀y∈B,fderiv ℝ g y (chargedNativePhysicalDriftVector A g y)=v 0 (L y)*p 0 (L y)+v 1 (L y)*p 1 (L y):=by
 intro L P Γ p w v y hy
 let b:=trueChargedAngularBasis
 have xy:P (L y)=y:=by ext <;> simp [P,L,chargedGaussianAngleProjection,chargedGaussianAngleInjection,axisRead,eAxis]
 have basis(i:Fin 2):P (eAxis (actualNHScreenIx i))=b i:=by
   fin_cases i <;> ext <;> simp [P,b,trueChargedAngularBasis,actualNHScreenIx,chargedGaussianAngleProjection,axisRead,eAxis]
 have d(i:Fin 2):p i (L y)=fderiv ℝ g y (b i):=by
   have dg:DifferentiableAt ℝ g (P (L y)):=by rw [xy];exact (gs.contDiffAt (bo.mem_nhds hy)).differentiableAt (by simp)
   change fderiv ℝ (g ∘ P) (L y) (eAxis (actualNHScreenIx i))=_
   rw [(dg.hasFDerivAt.comp (L y) P.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,xy,basis]
 let η:=chargedNativePhysicalDriftOneForm A g y
 have row(i:Fin 2):η (b i)=w i (L y):=by
   change fderiv ℝ g y (b i)+g y*chargedPhysicalDrift A (L y) (b i)=p i (L y)+g (P (L y))*actualNHScreenOneForm A.h₁ A.h₂ i (L y)
   rw [d,xy];fin_cases i <;> simp [b,trueChargedAngularBasis,chargedPhysicalDrift,chargedPhysicalPlaneForm,actualNHScreenOneForm]
 have dual:chargedNativePhysicalDriftVector A g y=(v 0 (L y),v 1 (L y)):=
   (the_sharp_and_the_norm_on_the_actual_restricted_screen_are_the_two_original_four_dimensional_screen_components_and_its_contraction A y η w row).1
 rw [dual, d 0,d 1]
 let v₀:=v 0 (L y);let v₁:=v 1 (L y)
 have dec:((v₀,v₁):Y)=v₀ • b 0+v₁ • b 1:=by ext <;> simp [b,trueChargedAngularBasis]
 calc fderiv ℝ g y (v₀,v₁)=fderiv ℝ g y (v₀ • b 0+v₁ • b 1):=congrArg _ dec
      _=_:=by simp only [map_add,map_smul,smul_eq_mul,v₀,v₁]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_divergence_of_the_genuine_angular_gradient_density_can_be_read_from_any_smooth_original_gaussian_scalar_agreeing_on_that_same_zero_section
#print axioms EMClassification.C30RSeatEnds.differentiating_the_actual_angular_density_in_its_own_native_drift_is_the_literal_old_raised_covector_applied_to_that_same_density_on_the_zero_section
