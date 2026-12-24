import C30RSeatEndsTheNativeDivergenceOfARaisedPhysicalScreenCovectorAndTheTrueProductWithItsAngularShearAreTheActualCoordinateFluxOfTheSameMeasuredArea
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive EMClassification.Tod4 EMClassification.WedgeEdge EMClassification.Tod3.StationaryRicci
noncomputable section
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

/-- Cartan's identity and the radial Einstein equation put the two apparently
second-order parts of the physical compact-screen current in tensorial form.
Both apply to the original angular coefficients, before any integration. -/
theorem the_actual_native_shear_current_and_its_Hamiltonian_weight_are_read_in_the_same_physical_screen_by_the_drift_exterior_derivative_and_radial_Einstein_scalar
 {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(op:IsOpen U)(x:SpaceTimeModel)(hx:x∈U)(ax:axisRead 1 x=0)
 (einstein:∀i j,ricci A.metric x i j=2*emStress A.metric A.field x i j)
 (maxwell:∀i j k,exteriorDerivative (hodgeTwo A.metric A.field) x i j k=0)
 (Γ:SpaceTimeModel→ℝ)(gs:ContDiffOn ℝ ∞ Γ U):
 let D:=originalNHNativeAngularDerivative
 let p:=fun i=>D i Γ
 let n:=actualNHScreenOneForm A.h₁ A.h₂
 let W:=fun i z=>p i z+Γ z*n i z
 let h:=fun i j (z:SpaceTimeModel)=>actualNHScreenInverse A.a A.b A.c z i j
 let v:=originalNHNativeRaised A W
 let S:=originalNHNativeSymmetricDerivative A W
 let a:=originalNHNativeNormSquare A W
 let Δ:=∑i:Fin 2,∑j:Fin 2,h i j x*originalNHNativeCovectorDerivative A p i j x
 let Q:=actualNHScreenElectromagneticPotential A.ψ A.a A.b A.c A.ζ x
 (∑i:Fin 2,∑j:Fin 2,h i j x*S i j x)=0 →
 (∀j,2*(∑i:Fin 2,v i x*S i j x)=D j a x+
     ∑i:Fin 2,v i x*(D i (W j) x-D j (W i) x)) ∧
 2*Γ x*Q-Δ=(∑i:Fin 2,v i x*n i x)-2*Γ x*A.ellV x:=by
 intro D p n W h v S a Δ Q sol
 let d:=originalNHNativeCovectorDerivative A
 let K:=fun k i j=>actualNHScreenChristoffel A.a A.b A.c x k i j
 have diff (f:SpaceTimeModel→ℝ)(sm:ContDiffOn ℝ ∞ f U):DifferentiableAt ℝ f x:=(sm.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have ps(i:Fin 2):ContDiffOn ℝ ∞ (p i) U:=actual_chartPartial_smoothCoefficients Γ U op gs (actualNHScreenIx i)
 have ns(i:Fin 2):ContDiffOn ℝ ∞ (n i) U:=A.screen_h_smooth i
 have ws(i:Fin 2):ContDiffOn ℝ ∞ (W i) U:=(ps i).add (gs.mul (ns i))
 have tors(k i j:Fin 2):K k i j=K k j i:=congrFun (the_actual_horizon_screen_connection_has_zero_torsion_on_its_own_two_original_direction_labels A k i j) x
 have anti(i j:Fin 2):D i (W j) x-D j (W i) x=d W i j x-d W j i x:=by
   change _=(D i (W j) x-∑k:Fin 2,K k i j*W k x)-(D j (W i) x-∑k:Fin 2,K k j i*W k x)
   rw [show (∑k:Fin 2,K k i j*W k x)=(∑k:Fin 2,K k j i*W k x) from Finset.sum_congr rfl (fun k _=>by rw [tors k i j])];ring
 have norm:=the_same_original_screen_pays_the_derivative_of_its_own_drift_norm_its_material_advection_and_its_two_shear_legs_before_integrating A op x hx W (fun i=>diff _ (ws i))
 constructor
 · intro j
   have nj:D j a x=2*(∑i:Fin 2,v i x*d W j i x):=norm.1 j
   simp only [nj,anti,Fin.sum_univ_two,S,originalNHNativeSymmetricDerivative,d];ring
 · have hs:h 1 0 x=h 0 1 x:=rfl
   have trace:(∑i:Fin 2,∑j:Fin 2,h i j x*d W i j x)=0:=by
     change (∑i:Fin 2,∑j:Fin 2,h i j x*((d W i j x+d W j i x)/2))=0 at sol
     simp only [Fin.sum_univ_two,hs] at sol ⊢;linarith only [sol]
   have rule(i j:Fin 2):d W i j x=d p i j x+p i x*n j x+Γ x*d n i j x:=by
     have df:=((diff _ (ps j)).hasFDerivAt.add ((diff _ gs).hasFDerivAt.mul (diff _ (ns j)).hasFDerivAt)).fderiv
     have ru:D i (W j) x=D i (p j) x+p i x*n j x+Γ x*D i (n j) x:=by
       change fderiv ℝ (fun z=>p j z+Γ z*n j z) x (eAxis (actualNHScreenIx i))=_
       rw [show fderiv ℝ (fun z=>p j z+Γ z*n j z) x=_ from df]
       simp only [D,p,originalNHNativeAngularDerivative,chartPartial,_root_.add_apply,_root_.smul_apply,smul_eq_mul];ring
     change D i (W j) x-(∑k:Fin 2,K k i j*W k x)=
       (D i (p j) x-(∑k:Fin 2,K k i j*p k x))+p i x*n j x+Γ x*(D i (n j) x-(∑k:Fin 2,K k i j*n k x))
     rw [ru];simp only [Fin.sum_univ_two,W];ring
   let nv:=originalNHNativeRaised A n
   have rd(i:Fin 2):(fun z=>actualNHScreenRaisedH A.h₁ A.h₂ A.a A.b A.c z i)=nv i:=by
     funext z;simp [nv,n,actualNHScreenRaisedH,originalNHNativeRaised,actualNHScreenOneForm,Fin.sum_univ_two]
   have flux:=the_true_measured_divergence_of_an_original_raised_screen_one_form_is_its_own_unweighted_coordinate_flux A op x hx n (fun i=>diff _ (ns i))
   have dr(i j:Fin 2):D i (nv j) x=(∑k:Fin 2,h j k x*d n i k x)-(∑k:Fin 2,K j i k*nv k x):=flux.2.1 i j
   have trueDiv:actualNHScreenDivergenceRaisedH A.h₁ A.h₂ A.a A.b A.c x=(∑i:Fin 2,∑j:Fin 2,h i j x*d n i j x):=by
     unfold actualNHScreenDivergenceRaisedH
     have rv(i:Fin 2):actualNHScreenRaisedH A.h₁ A.h₂ A.a A.b A.c x i=nv i x:=congrFun (rd i) x
     simp_rw [rd,rv]
     change (∑i:Fin 2,D i (nv i) x)+(∑i:Fin 2,∑j:Fin 2,K i i j*nv j x)=_
     simp only [dr,Fin.sum_univ_two];ring
   have vr:A.ellV x=actualNHScreenNormSquared A.h₁ A.h₂ A.a A.b A.c x/2-actualNHScreenDivergenceRaisedH A.h₁ A.h₂ A.a A.b A.c x/2-Q:=(A.actual_same_sourcefree_electrovac_produces_near_horizon_screen_equations op x hx ax einstein maxwell).2.1
   rw [vr,trueDiv]
   change _=(∑i:Fin 2,(∑j:Fin 2,h i j x*W j x)*n i x)-2*Γ x*((∑i:Fin 2,∑j:Fin 2,h i j x*n i x*n j x)/2-(∑i:Fin 2,∑j:Fin 2,h i j x*d n i j x)/2-Q)
   simp only [Δ,Fin.sum_univ_two,rule,W,hs] at trace ⊢
   linear_combination -trace
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_native_shear_current_and_its_Hamiltonian_weight_are_read_in_the_same_physical_screen_by_the_drift_exterior_derivative_and_radial_Einstein_scalar
