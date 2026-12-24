import C30RSeatEndsTheMaxwellEquationOfTheSameLimitingChargedMaterialEndConvertsItsTwoActualWeightedPotentialDerivativesToThePointwiseNormAndWedgeOfTheOriginalPhysicalDriftR2
import C30RSeatEndsTheNativeDivergenceOfARaisedPhysicalScreenCovectorAndTheTrueProductWithItsAngularShearAreTheActualCoordinateFluxOfTheSameMeasuredArea
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive EMClassification.Tod4 EMClassification.WedgeEdge EMClassification.Tod3.StationaryRicci
noncomputable section

private theorem nh_max_flux_prod
 (i:Fin 2)(x:SpaceTimeModel)(f g:SpaceTimeModel→ℝ)(df:DifferentiableAt ℝ f x)(dg:DifferentiableAt ℝ g x):
 originalNHNativeAngularDerivative i (fun z=>f z*g z) x=
 originalNHNativeAngularDerivative i f x*g x+f x*originalNHNativeAngularDerivative i g x:=by
 have d:=(df.hasFDerivAt.mul dg.hasFDerivAt).fderiv
 change fderiv ℝ (fun z=>f z*g z) x (eAxis (actualNHScreenIx i))=_
 rw [show fderiv ℝ (fun z=>f z*g z) x=_ from d]
 simp only [originalNHNativeAngularDerivative,chartPartial,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
 ring
private theorem nh_max_flux_sub
 (i:Fin 2)(x:SpaceTimeModel)(f g:SpaceTimeModel→ℝ)(df:DifferentiableAt ℝ f x)(dg:DifferentiableAt ℝ g x):
 originalNHNativeAngularDerivative i (fun z=>f z-g z) x=originalNHNativeAngularDerivative i f x-originalNHNativeAngularDerivative i g x:=by
 have d:=(df.hasFDerivAt.sub dg.hasFDerivAt).fderiv
 change fderiv ℝ (fun z=>f z-g z) x (eAxis (actualNHScreenIx i))=_
 rw [show fderiv ℝ (fun z=>f z-g z) x=_ from d];rfl
private theorem nh_max_flux_add
 (i:Fin 2)(x:SpaceTimeModel)(f g:SpaceTimeModel→ℝ)(df:DifferentiableAt ℝ f x)(dg:DifferentiableAt ℝ g x):
 originalNHNativeAngularDerivative i (fun z=>f z+g z) x=originalNHNativeAngularDerivative i f x+originalNHNativeAngularDerivative i g x:=by
 have d:=(df.hasFDerivAt.add dg.hasFDerivAt).fderiv
 change fderiv ℝ (fun z=>f z+g z) x (eAxis (actualNHScreenIx i))=_
 rw [show fderiv ℝ (fun z=>f z+g z) x=_ from d];rfl

theorem the_genuine_old_charged_angular_metric_and_its_actual_two_weighted_maxwell_potentials_pay_the_whole_physical_curl_with_the_same_drift_work_and_its_true_error_energy
 {O:Set SpaceTimeModel}(g:ActualSmoothNHWrittenData O)(op:IsOpen O)
 (Γ:SpaceTimeModel→ℝ)(gs:ContDiffOn ℝ ∞ Γ O)(x:SpaceTimeModel)(hx:x∈O)
 (ax:axisRead 1 x=0)(gp:0<Γ x)
 (einstein:∀i j,ricci g.metric x i j=2*emStress g.metric g.field x i j)
 (maxwell:∀i j k,exteriorDerivative (hodgeTwo g.metric g.field) x i j k=0):
 let D:=originalNHNativeAngularDerivative;let h:=fun i j=>actualNHScreenInverse g.a g.b g.c x i j
 let ρ:=actualNHScreenDensity g.a g.b g.c;let β:=actualNHScreenPhysicalMagnetism g.a g.b g.c g.ζ
 let P:=actualNHScreenElectromagneticPotential g.ψ g.a g.b g.c g.ζ
 let U:=fun z=>Γ z*g.ψ z;let V:=fun z=>Γ z*β z
 let W:=fun (i:Fin 2) z=>D i Γ z+Γ z*actualNHScreenOneForm g.h₁ g.h₂ i z
 let v:=originalNHNativeRaised g W;let j:=fun (i:Fin 2) z=>ρ z*v i z
 let star:=originalMaterialScreenStarLinear g.a g.b g.c x
 let B:Fin 2→ℝ:=(fun i=>D i V x)-U x • star ((Γ x)⁻¹ • (fun i=>W i x))
 let f:=fun z=>Γ z*P z
 let m₁:=fun z=>(2:ℝ)*U z*D 1 V z-f z*j 0 z
 let m₀:=fun z=>(2:ℝ)*U z*D 0 V z+f z*j 1 z
 (∑i:Fin 2,D i (j i) x)=0 →
 D 0 m₁ x-D 1 m₀ x=
  ρ x*(P x*(∑i:Fin 2,v i x*D i Γ x)-2*(∑i:Fin 2,∑k:Fin 2,h i k*B i*B k)):=by
 intro D h ρ β P U V W v j star B f m₁ m₀ divj
 have sm{p:SpaceTimeModel→ℝ}(reg:ContDiffOn ℝ ∞ p O):DifferentiableAt ℝ p x:=
   (reg.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have dΓ:=sm gs
 have Us:ContDiffOn ℝ ∞ U O:=gs.mul g.ψC
 have Vs:ContDiffOn ℝ ∞ V O:=gs.mul g.screen_magnetic_scalar_smooth
 have Ps:ContDiffOn ℝ ∞ P O:=(g.ψC.pow 2).add (g.screen_magnetic_scalar_smooth.pow 2)
 have fw:DifferentiableAt ℝ f x:=sm (gs.mul Ps)
 have Wd(i:Fin 2):DifferentiableAt ℝ (W i) x:=sm ((actual_chartPartial_smoothCoefficients Γ O op gs (actualNHScreenIx i)).add (gs.mul (g.screen_h_smooth i)))
 obtain ⟨vd,_,_⟩:=the_true_measured_divergence_of_an_original_raised_screen_one_form_is_its_own_unweighted_coordinate_flux g op x hx W Wd
 have jd(i:Fin 2):DifferentiableAt ℝ (j i) x:=(sm g.screen_volume_smooth).mul (vd i)
 have dVd(i:Fin 2):DifferentiableAt ℝ (D i V) x:=sm (actual_chartPartial_smoothCoefficients V O op Vs (actualNHScreenIx i))
 have sym:D 0 (D 1 V) x=D 1 (D 0 V) x:=
   EMClassification.Tod3.RestHarmonic.rest_scalar_second_derivatives_commute _ x ((Vs.contDiffAt (op.mem_nhds hx)).of_le (by simp)) _ _
 let J:=fun z=>U z*U z+V z*V z
 have Jeq:J=(fun z=>Γ z*f z):=by
   funext z;change (Γ z*g.ψ z)*(Γ z*g.ψ z)+(Γ z*β z)*(Γ z*β z)=Γ z*(Γ z*((g.ψ z)^2+(β z)^2));ring
 have JJ(i:Fin 2):D i J x=D i Γ x*f x+Γ x*D i f x:=by rw [Jeq];exact nh_max_flux_prod i x Γ f dΓ fw
 have wedge:actualNHScreenWedge (fun i=>D i J x) (star ((Γ x)⁻¹ • (fun i=>W i x)))=
     (ρ x/Γ x)*(∑i:Fin 2,v i x*D i J x):=by
   have E:=(the_star_of_the_genuine_positive_angular_metric_squares_to_minus_identity_and_its_wedge_with_the_original_one_form_is_minus_the_true_norm_times_the_actual_area g.a g.b g.c x (g.positive x hx)).2 ((Γ x)⁻¹ • (fun i=>W i x)) (fun i=>D i J x)
   have anti(s t:Fin 2→ℝ):actualNHScreenWedge s t= -actualNHScreenWedge t s:=by unfold actualNHScreenWedge;ring
   rw [anti,E]
   simp only [Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul,originalNHNativeRaised,div_eq_mul_inv,v]
   have symg:actualNHScreenInverse g.a g.b g.c x 1 0=actualNHScreenInverse g.a g.b g.c x 0 1:=rfl
   rw [symg];ring
 have M:=(the_true_charged_horizon_maxwell_equation_identifies_the_differential_of_its_own_weighted_potentials_and_the_whole_error_energy_with_the_original_angular_two_form g op x hx ax einstein maxwell Γ gs gp).2
 change -2*ρ x*(∑i:Fin 2,∑k:Fin 2,h i k*B i*B k)=2*actualNHScreenWedge (fun i=>D i U x) (fun i=>D i V x)-actualNHScreenWedge (fun i=>D i J x) (star ((Γ x)⁻¹ • (fun i=>W i x))) at M
 rw [wedge] at M
 let V₂:=fun z=>(2:ℝ)*U z
 have V₂d:DifferentiableAt ℝ V₂ x:=(differentiableAt_const (2:ℝ)).mul (sm Us)
 have V₂read(i:Fin 2):D i V₂ x=2*D i U x:=by
   rw [show D i V₂ x=_ from nh_max_flux_prod i x (fun _=>2) U (differentiableAt_const (2:ℝ)) (sm Us)]
   change fderiv ℝ (fun _:SpaceTimeModel=>(2:ℝ)) x (eAxis (actualNHScreenIx i))*U x+2*D i U x=_
   simp
 have cv₁:D 0 m₁ x=D 0 V₂ x*D 1 V x+V₂ x*D 0 (D 1 V) x-(D 0 f x*j 0 x+f x*D 0 (j 0) x):=by
   rw [show D 0 m₁ x=_ from nh_max_flux_sub 0 x _ _ (V₂d.mul (dVd 1)) (fw.mul (jd 0)),nh_max_flux_prod 0 x V₂ (D 1 V) V₂d (dVd 1),nh_max_flux_prod 0 x f (j 0) fw (jd 0)]
 have cv₀:D 1 m₀ x=D 1 V₂ x*D 0 V x+V₂ x*D 1 (D 0 V) x+(D 1 f x*j 1 x+f x*D 1 (j 1) x):=by
   rw [show D 1 m₀ x=_ from nh_max_flux_add 1 x _ _ (V₂d.mul (dVd 0)) (fw.mul (jd 1)),nh_max_flux_prod 1 x V₂ (D 0 V) V₂d (dVd 0),nh_max_flux_prod 1 x f (j 1) fw (jd 1)]
 rw [cv₁,cv₀,V₂read,V₂read,sym]
 simp only [Fin.sum_univ_two,actualNHScreenWedge,JJ] at M ⊢
 rw [Fin.sum_univ_two] at divj
 field_simp [gp.ne'] at M
 change _=ρ x*(P x*(v 0 x*D 0 Γ x+v 1 x*D 1 Γ x)-2*_) 
 change D 0 (j 0) x+D 1 (j 1) x=0 at divj
 have reduced: -2*ρ x*(h 0 0*B 0*B 0+h 0 1*B 0*B 1+(h 1 0*B 1*B 0+h 1 1*B 1*B 1))=
   2*(D 0 U x*D 1 V x-D 1 U x*D 0 V x)-ρ x*(P x*(v 0 x*D 0 Γ x+v 1 x*D 1 Γ x)+v 0 x*D 0 f x+v 1 x*D 1 f x):=by
   apply (mul_left_cancel₀ gp.ne')
   have fx:f x=Γ x*P x:=rfl
   rw [fx] at M
   linear_combination M
 have jx(i:Fin 2):j i x=ρ x*v i x:=rfl
 rw [jx,jx]
 linear_combination -reduced - (f x)*divj
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_old_charged_angular_metric_and_its_actual_two_weighted_maxwell_potentials_pay_the_whole_physical_curl_with_the_same_drift_work_and_its_true_error_energy
