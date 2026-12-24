import C30RSeatEndsTheSameChargedHorizonEinsteinEquationWithTheVanishingActualShearGivesTheMaterialInvarianceOfTheTrueAngularLaplacianAndTheExactHamiltonianGradientR2
import C30RSeatEndsTheActualChargedHorizonCurrentIsIntrinsicBeforeIntegratingBecauseItsTwoGeometricTermsUseOnlyTheDriftNormExteriorDerivativeAndRadialEinsteinScalarR2
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "D" => originalNHNativeAngularDerivative

private theorem diffQuot {x:E}{f g:E→ℝ}(df:DifferentiableAt ℝ f x)(dg:DifferentiableAt ℝ g x)(nz:g x≠0):DifferentiableAt ℝ (fun z=>f z/g z) x:=by
 rw [show (fun z=>f z/g z)=f*g⁻¹ by funext z;exact div_eq_mul_inv _ _]
 exact df.mul (dg.inv nz)
private theorem quotientD (i:Fin 2)(x:E)(f g:E→ℝ)(df:DifferentiableAt ℝ f x)(dg:DifferentiableAt ℝ g x)(nz:g x≠0):
 D i (fun z=>f z/g z) x=D i f x/g x-f x*D i g x/(g x)^2:=by
 have loc:(fun z=>f z/g z*g z)=ᶠ[𝓝 x]f:=by
   filter_upwards [dg.continuousAt.eventually_ne nz] with z hz using div_mul_cancel₀ (f z) hz
 have same:D i (fun z=>f z/g z*g z) x=D i f x:=by unfold originalNHNativeAngularDerivative chartPartial;rw [loc.fderiv_eq]
 have dfq:=diffQuot df dg nz
 have rule:D i (fun z=>f z/g z*g z) x=D i (fun z=>f z/g z) x*g x+(f x/g x)*D i g x:=by
   change fderiv ℝ (fun z=>f z/g z*g z) x (eAxis (actualNHScreenIx i))=_
   rw [show fderiv ℝ (fun z=>f z/g z*g z) x=_ from (dfq.hasFDerivAt.mul dg.hasFDerivAt).fderiv]
   simp only [originalNHNativeAngularDerivative,chartPartial,_root_.add_apply,_root_.smul_apply,smul_eq_mul];ring
 rw [same] at rule;field_simp [nz] at rule ⊢;nlinarith only [rule]

/-- The lapse here is the original Gaussian νν quadratic coefficient, not
a new angular scalar chosen to meet the Hamiltonian identity. -/
theorem the_original_gaussian_coefficient_times_its_density_minus_the_native_drift_norm_over_that_density_is_the_material_Hamiltonian_minus_the_same_weighted_charge_over_the_same_density
 {O:Set E}(A:ActualSmoothNHWrittenData O)(op:IsOpen O)(x:E)(hx:x∈O)(ax:axisRead 1 x=0)
 (em:EinsteinMaxwellAt A.metric A.field x)(Γ:E→ℝ)(gs:ContDiffOn ℝ ∞ Γ O)(pos:0<Γ x):
 let p:=fun k=>D k Γ
 let n:=actualNHScreenOneForm A.h₁ A.h₂
 let w:=fun k (z:E)=>p k z+Γ z*n k z
 let v:=originalNHNativeRaised A w
 let h:=fun i j (z:E)=>actualNHScreenInverse A.a A.b A.c z i j
 let S:=originalNHNativeSymmetricDerivative A w
 let Δ:=∑i:Fin 2,∑j:Fin 2,h i j x*originalNHNativeCovectorDerivative A p i j x
 let a:=originalNHNativeNormSquare A w x
 let β:=actualNHScreenPhysicalMagnetism A.a A.b A.c A.ζ
 let J:=(Γ x*A.ψ x)^2+(Γ x*β x)^2
 (∑i:Fin 2,∑j:Fin 2,h i j x*S i j x)=0→(∑i:Fin 2,v i x*p i x)=0→
 Γ x*A.ellV x-a/Γ x=(Δ-a/Γ x)/2-J/Γ x:=by
 intro p n w v h S Δ a β J zero WG
 let P:=actualNHScreenElectromagneticPotential A.ψ A.a A.b A.c A.ζ x
 have rad:2*Γ x*P-Δ=(∑i:Fin 2,v i x*n i x)-2*Γ x*A.ellV x:=
   (the_actual_native_shear_current_and_its_Hamiltonian_weight_are_read_in_the_same_physical_screen_by_the_drift_exterior_derivative_and_radial_Einstein_scalar A op x hx ax em.1 em.2.2 Γ gs zero).2
 have squared:a=Γ x*(∑i:Fin 2,v i x*n i x):=by
   have ag:a=∑i:Fin 2,v i x*w i x:=by
     change (∑i:Fin 2,∑j:Fin 2,h i j x*w i x*w j x)=∑i:Fin 2,(∑j:Fin 2,h i j x*w j x)*w i x
     simp only [Fin.sum_univ_two];ring
   rw [ag,Fin.sum_univ_two,Fin.sum_univ_two];simp only [w]
   rw [Fin.sum_univ_two] at WG;linear_combination WG
 have charge:J=(Γ x)^2*P:=by change (Γ x*A.ψ x)^2+(Γ x*β x)^2=(Γ x)^2*((A.ψ x)^2+(β x)^2);ring
 rw [charge];field_simp [pos.ne']
 nlinarith only [rad,squared,congrArg (fun t:ℝ=>Γ x*t) rad]

theorem the_same_actual_gaussian_lapse_Hamiltonian_has_zero_angular_derivative_everywhere_on_the_original_axis_after_the_physical_Maxwell_and_shear_squares_and_material_density_derivative_vanish
 {U:Set E}(A:ActualSmoothNHWrittenData U)(op:IsOpen U)(B:Set Y)(bo:IsOpen B)(axis:MapsTo chargedGaussianAngleInjection B U)
 (Γ:E→ℝ)(gs:ContDiffOn ℝ ∞ Γ U)(pos:∀z∈U,axisRead 1 z=0→0<Γ z)(em:∀z∈U,axisRead 1 z=0→EinsteinMaxwellAt A.metric A.field z):
 let L:=chargedGaussianAngleInjection
 let p:=fun k=>D k Γ
 let n:=actualNHScreenOneForm A.h₁ A.h₂
 let w:=fun k (z:E)=>p k z+Γ z*n k z
 let v:=originalNHNativeRaised A w
 let h:=fun i j (z:E)=>actualNHScreenInverse A.a A.b A.c z i j
 let S:=originalNHNativeSymmetricDerivative A w
 let Hs:=originalNHNativeCovectorDerivative A p
 let Δ:=fun z=>∑i:Fin 2,∑j:Fin 2,h i j z*Hs i j z
 let a:=originalNHNativeNormSquare A w
 let H:=fun z=>(Δ z-a z/Γ z)/2
 let β:=actualNHScreenPhysicalMagnetism A.a A.b A.c A.ζ
 let P:=actualNHScreenElectromagneticPotential A.ψ A.a A.b A.c A.ζ
 let U₀:=fun z=>Γ z*A.ψ z;let U₁:=fun z=>Γ z*β z
 let J:=fun z=>U₀ z*U₀ z+U₁ z*U₁ z
 let defB:=fun x=>(fun k=>D k U₁ x)-U₀ x • originalMaterialScreenStarLinear A.a A.b A.c x ((Γ x)⁻¹ • (fun k=>w k x))
 let Z:=fun z=>Γ z*A.ellV z-a z/Γ z
 (∀x∈U,axisRead 1 x=0→(∑i:Fin 2,∑j:Fin 2,h i j x*S i j x)=0)→
 (∀y∈B,∀i j,S i j (L y)=0)→(∀y∈B,∀i,defB (L y) i=0)→(∀y∈B,(∑i:Fin 2,v i (L y)*p i (L y))=0)→
 ∀y∈B,let x:=L y;(∀i,D i Z x=0) ∧ (∀i,D i J x=0) ∧
   Z x=H x-J x/Γ x:=by
 intro L p n w v h S Hs Δ a H β P U₀ U₁ J defB Z tr sz bz WG
 have ax(y:Y):axisRead 1 (L y)=0:=by simp [L,chargedGaussianAngleInjection,axisRead,eAxis]
 have src:=the_original_hamiltonian_gradient_and_the_original_Killing_derivative_of_the_angular_laplacian_follow_on_the_actual_zero_section_from_its_vanishing_two_physical_squares A op Γ gs pos (fun z hz az=>(em z hz az).1) (fun z hz az=>(em z hz az).2.2) (fun z hz az=>(em z hz az).2.1) B bo axis tr sz bz
 have val(y:Y)(hy:y∈B):Z (L y)=H (L y)-J (L y)/Γ (L y):=by
   have g₀:=the_original_gaussian_coefficient_times_its_density_minus_the_native_drift_norm_over_that_density_is_the_material_Hamiltonian_minus_the_same_weighted_charge_over_the_same_density A op (L y) (axis hy) (ax y) (em _ (axis hy) (ax y)) Γ gs (pos _ (axis hy) (ax y)) (tr _ (axis hy) (ax y)) (WG y hy)
   simpa only [pow_two] using g₀
 intro y hy x
 have hx:x∈U:=axis hy
 have ap:0<Γ x:=pos x hx (ax y)
 have j0(i:Fin 2):D i J x=0:=(the_zero_original_Maxwell_defect_makes_the_weighted_charge_stationary_and_the_real_electromagnetic_current_the_derivative_of_its_two_weighted_potentials A op Γ gs x hx (ax y) ap (em x hx (ax y)).1 (em x hx (ax y)).2.2 (bz y hy)).2.1 i
 refine ⟨?_,j0,val y hy⟩
 have cont{f:E→ℝ}(s:ContDiffOn ℝ ∞ f U):DifferentiableAt ℝ f x:=(s.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have ds(i:Fin 2):ContDiffOn ℝ ∞ (p i) U:=actual_chartPartial_smoothCoefficients Γ U op gs (actualNHScreenIx i)
 have ws(i:Fin 2):ContDiffOn ℝ ∞ (w i) U:=(ds i).add (gs.mul (A.screen_h_smooth i))
 have hs(i j:Fin 2):ContDiffOn ℝ ∞ (h i j) U:=A.screen_inverse_entries_smooth i j
 have hess(i j:Fin 2):ContDiffOn ℝ ∞ (Hs i j) U:=by
   change ContDiffOn ℝ ∞ (fun z=>D i (p j) z-∑k:Fin 2,actualNHScreenChristoffel A.a A.b A.c z k i j*p k z) U
   simp only [Fin.sum_univ_two];exact (actual_chartPartial_smoothCoefficients _ U op (ds j) _).sub (((A.screen_connection_smooth op 0 i j).mul (ds 0)).add ((A.screen_connection_smooth op 1 i j).mul (ds 1)))
 have dΔ:DifferentiableAt ℝ Δ x:=by
   dsimp only [Δ];simp only [Fin.sum_univ_two];exact cont ((((hs 0 0).mul (hess 0 0)).add ((hs 0 1).mul (hess 0 1))).add (((hs 1 0).mul (hess 1 0)).add ((hs 1 1).mul (hess 1 1))))
 have da:DifferentiableAt ℝ a x:=by
   change DifferentiableAt ℝ (fun z=>∑i:Fin 2,∑j:Fin 2,h i j z*w i z*w j z) x
   simp only [Fin.sum_univ_two];exact cont (((((hs 0 0).mul (ws 0)).mul (ws 0)).add (((hs 0 1).mul (ws 0)).mul (ws 1))).add ((((hs 1 0).mul (ws 1)).mul (ws 0)).add (((hs 1 1).mul (ws 1)).mul (ws 1))))
 have dΓ:=cont gs
 have daq:=diffQuot da dΓ ap.ne'
 have base:DifferentiableAt ℝ (fun z=>Δ z-a z/Γ z) x:=dΔ.sub daq
 have dH:DifferentiableAt ℝ H x:=by
   change DifferentiableAt ℝ (fun z=>(Δ z-a z/Γ z)/(2:ℝ)) x
   exact diffQuot base (differentiableAt_const _) (by norm_num)
 have dJ:DifferentiableAt ℝ J x:=by
   have du:=gs.mul A.ψC;have dv:=gs.mul A.screen_magnetic_scalar_smooth
   exact cont ((du.mul du).add (dv.mul dv))
 have dJq:=diffQuot dJ dΓ ap.ne'
 have dZ:DifferentiableAt ℝ Z x:=(dΓ.mul (cont A.ellC)).sub daq
 have jId:J x=(Γ x)^2*P x:=by change (Γ x*A.ψ x)*(Γ x*A.ψ x)+(Γ x*β x)*(Γ x*β x)=(Γ x)^2*((A.ψ x)^2+(β x)^2);ring
 intro k
 have germ:=the_same_actual_angular_zero_section_identifies_both_tangential_derivatives_from_its_own_equal_germ Z (fun z=>H z-J z/Γ z) y dZ (dH.sub dJq) (by filter_upwards [bo.mem_nhds hy] with z hz;exact val z hz) k
 have diff:D k (fun z=>H z-J z/Γ z) x=D k H x-D k (fun z=>J z/Γ z) x:=by
   change fderiv ℝ (fun z=>H z-J z/Γ z) x (eAxis (actualNHScreenIx k))=_
   rw [show fderiv ℝ (fun z=>H z-J z/Γ z) x=_ from (dH.hasFDerivAt.sub dJq.hasFDerivAt).fderiv];rfl
 have hH:=((src y hy).2 k)
 change D k H x= -P x*p k x+(∑i:Fin 2,v i x*p i x)*w k x/(2*(Γ x)^2) at hH
 rw [WG y hy] at hH
 simp only [zero_mul,zero_div,add_zero] at hH
 rw [germ,diff,hH,quotientD k x J Γ dJ dΓ ap.ne',j0,jId]
 change -P x*p k x-(0/Γ x-(Γ x)^2*P x*p k x/(Γ x)^2)=0
 field_simp [ap.ne'];ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_gaussian_coefficient_times_its_density_minus_the_native_drift_norm_over_that_density_is_the_material_Hamiltonian_minus_the_same_weighted_charge_over_the_same_density
#print axioms EMClassification.C30RSeatEnds.the_same_actual_gaussian_lapse_Hamiltonian_has_zero_angular_derivative_everywhere_on_the_original_axis_after_the_physical_Maxwell_and_shear_squares_and_material_density_derivative_vanish
