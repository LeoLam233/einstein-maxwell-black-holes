import C30RSeatEndsTheActualChargedAngularMetricAndTheOneDensityGradientDetermineTheirSingleIntrinsicDriftVectorAndItsNormOnEveryPhysicalGaussianOverlap
import C30RSeatEndsTheTwoActualEinsteinMaxwellDensityCurrentsFromTheSameNativeGaussianGiveTheVerySameIntrinsicCovectorBeforeApplyingCompactAngularStokes
open Set Function Filter Matrix
open scoped Topology ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.StationaryPrimitive Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => ℝ×ℝ
local notation "α" => (Y→L[ℝ]ℝ)

def trueChargedAngularBasis (i:Fin 2):Y:=if i=0 then (1,0) else (0,1)
private theorem injectionBasis (i:Fin 2):chargedGaussianAngleInjection (trueChargedAngularBasis i)=eAxis (actualNHScreenIx i):=by
 fin_cases i <;> simp [trueChargedAngularBasis,chargedGaussianAngleInjection,actualNHScreenIx]

theorem the_derivative_of_the_actual_restricted_scalar_in_each_angular_basis_is_exactly_the_same_four_dimensional_gaussian_derivative
 (f:E→ℝ)(y:Y)(df:DifferentiableAt ℝ f (chargedGaussianAngleInjection y))(i:Fin 2):
 fderiv ℝ (f ∘ chargedGaussianAngleInjection) y (trueChargedAngularBasis i)=originalNHNativeAngularDerivative i f (chargedGaussianAngleInjection y):=by
 rw [(df.hasFDerivAt.comp y chargedGaussianAngleInjection.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,injectionBasis]
 rfl

theorem contracting_the_true_exterior_derivative_on_the_actual_counted_zero_section_reads_the_antisymmetrized_four_dimensional_derivatives_on_both_original_angular_columns
 (a:Y→α)(w:Fin 2→E→ℝ)(y v:Y)(da:DifferentiableAt ℝ a y)
 (dw:∀i,DifferentiableAt ℝ (w i) (chargedGaussianAngleInjection y))
 (read:∀ᶠz in 𝓝 y,∀i,a z (trueChargedAngularBasis i)=w i (chargedGaussianAngleInjection z))
 (j:Fin 2):originalMaterialAngularVorticity a y v (trueChargedAngularBasis j)=
 ∑i:Fin 2,(![v.1,v.2]:Fin 2→ℝ) i*(originalNHNativeAngularDerivative i (w j) (chargedGaussianAngleInjection y)-
                   originalNHNativeAngularDerivative j (w i) (chargedGaussianAngleInjection y)):=by
 let U:=trueChargedAngularBasis
 let L:=fderiv ℝ a y
 have row(i k:Fin 2):L (U i) (U k)=originalNHNativeAngularDerivative i (w k) (chargedGaussianAngleInjection y):=by
   have eq:(fun z=>a z (U k))=ᶠ[𝓝 y](w k ∘ chargedGaussianAngleInjection):=read.mono (fun _ h=>h k)
   have d:=(da.hasFDerivAt.clm_apply (hasFDerivAt_const (x:=y) (c:=U k))).fderiv
   have val:=DFunLike.congr_fun (d.symm.trans (eq.fderiv_eq (𝕜:=ℝ))) (U i)
   have fin:=the_derivative_of_the_actual_restricted_scalar_in_each_angular_basis_is_exactly_the_same_four_dimensional_gaussian_derivative (w k) y (dw k) i
   change ((fderiv ℝ a y).flip (U k)) (U i)=_
   simpa only [_root_.add_apply,ContinuousLinearMap.comp_apply,_root_.zero_apply,map_zero,zero_add,add_zero] using val.trans fin
 have split:v=v.1 • U 0+v.2 • U 1:=by ext <;> simp [U,trueChargedAngularBasis]
 have left:L v (U j)=v.1*L (U 0) (U j)+v.2*L (U 1) (U j):=by
   conv_lhs => rw [split]
   simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
 have right:L (U j) v=v.1*L (U j) (U 0)+v.2*L (U j) (U 1):=by
   conv_lhs => rw [split]
   simp only [map_add,map_smul,smul_eq_mul]
 change L v (U j)-L (U j) v=_
 rw [left,right,row,row,row,row,Fin.sum_univ_two]
 change _=v.1*(_-_)+v.2*(_-_)
 ring

/-- Restricting a written covector gives the real raised screen vector
and its norm before changing to an adjacent physical angular room. -/
theorem the_sharp_and_the_norm_on_the_actual_restricted_screen_are_the_two_original_four_dimensional_screen_components_and_its_contraction
 {O:Set E}(A:ActualSmoothNHWrittenData O)(y:Y)(η:α)(w:Fin 2→E→ℝ)
 (read:∀i,η (trueChargedAngularBasis i)=w i (chargedGaussianAngleInjection y)):
 let x:=chargedGaussianAngleInjection y;let v:=chargedPhysicalPlaneSharp A x η
 v=(originalNHNativeRaised A w 0 x,originalNHNativeRaised A w 1 x) ∧
 η v=originalNHNativeNormSquare A w x:=by
 intro x v
 have e₀:η (1,0)=w 0 x:=read 0
 have e₁:η (0,1)=w 1 x:=read 1
 have atv:v=(originalNHNativeRaised A w 0 x,originalNHNativeRaised A w 1 x):=by
   let d:=gncScreenDet (A.a x) (A.b x) (A.c x)
   apply Prod.ext
   · change (A.c x*η (1,0)-A.b x*η (0,1))/d=∑j:Fin 2,actualNHScreenInverse A.a A.b A.c x 0 j*w j x
     rw [e₀,e₁,Fin.sum_univ_two]
     change (A.c x*w 0 x-A.b x*w 1 x)/d=A.c x/d*w 0 x+(-A.b x)/d*w 1 x
     ring
   · change (A.a x*η (0,1)-A.b x*η (1,0))/d=∑j:Fin 2,actualNHScreenInverse A.a A.b A.c x 1 j*w j x
     rw [e₀,e₁,Fin.sum_univ_two]
     change (A.a x*w 1 x-A.b x*w 0 x)/d=(-A.b x)/d*w 0 x+A.a x/d*w 1 x
     ring
 have split:v=v.1 • ((1,0):Y)+v.2 • ((0,1):Y):=by ext <;> simp
 refine ⟨atv,?_⟩
 calc
   η v=η (v.1 • ((1,0):Y)+v.2 • ((0,1):Y)):=congrArg η split
   _=originalNHNativeNormSquare A w x:=by
     simp only [map_add,map_smul,smul_eq_mul,e₀,e₁,atv,originalNHNativeNormSquare,originalNHNativeRaised,Fin.sum_univ_two]
     ring

theorem the_two_tangential_rows_of_the_genuine_Faraday_field_at_a_zero_gravity_horizon_are_its_true_magnetic_area_on_the_same_original_inputs
 {O:Set E}(A:ActualSmoothNHWrittenData O)(x:E)(v:Y)(j:Fin 2):
 A.ζ x*chargedTrueScreenArea v (trueChargedAngularBasis j)=
   ∑i:Fin 2,(![v.1,v.2]:Fin 2→ℝ) i*A.field x (actualNHScreenIx i) (actualNHScreenIx j):=by
 fin_cases j
 · change A.ζ x*(v.1*0-v.2*1)=_
   rw [Fin.sum_univ_two]
   change _=v.1*0+v.2*(-A.ζ x)
   ring
 · change A.ζ x*(v.1*1-v.2*0)=_
   rw [Fin.sum_univ_two]
   change _=v.1*A.ζ x+v.2*0
   ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.contracting_the_true_exterior_derivative_on_the_actual_counted_zero_section_reads_the_antisymmetrized_four_dimensional_derivatives_on_both_original_angular_columns
#print axioms EMClassification.C30RSeatEnds.the_sharp_and_the_norm_on_the_actual_restricted_screen_are_the_two_original_four_dimensional_screen_components_and_its_contraction
#print axioms EMClassification.C30RSeatEnds.the_two_tangential_rows_of_the_genuine_Faraday_field_at_a_zero_gravity_horizon_are_its_true_magnetic_area_on_the_same_original_inputs
