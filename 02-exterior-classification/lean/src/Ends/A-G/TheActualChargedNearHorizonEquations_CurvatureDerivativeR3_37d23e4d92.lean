import C30RSeatEndsTheAngularDivergenceOfTheTrueHorizonShearReadsAllDyadicAndMetricTermsOnTheSameZeroSectionWithoutDifferentiatingTheSpacetimeEquationsOffTheHorizon
import C30RSeatEndsDifferentiatingTheSameThreeScalarSourcesOfTheTrueElectrovacHorizonShearDoesNotRequireDerivativesOfCurvatureOrIndependentSourcePricesR3
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive EMClassification.Tod4 EMClassification.WedgeEdge EMClassification.Tod3.StationaryRicci
noncomputable section
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

/-- C30R density-shear at the actual physical axis.  All the angular
covariant derivatives and both raised covectors are computed from the
one metric; the Einstein and Maxwell equations are used only on r=0. -/
theorem the_original_limiting_electrovac_angular_metric_and_one_solenoidal_positive_density_pay_both_the_exact_gradient_of_the_density_hamiltonian_and_the_drift_contraction_of_its_shear_divergence
 {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(op:IsOpen U)
 (Γ:SpaceTimeModel→ℝ)(gs:ContDiffOn ℝ ∞ Γ U)(pos:∀z∈U,axisRead 1 z=0→0<Γ z)
 (einstein:∀z∈U,axisRead 1 z=0→∀i j,ricci A.metric z i j=2*emStress A.metric A.field z i j)
 (maxwell:∀z∈U,axisRead 1 z=0→∀i j k,exteriorDerivative (hodgeTwo A.metric A.field) z i j k=0):
 let D:=originalNHNativeAngularDerivative
 let p:=fun i=>D i Γ
 let n:=actualNHScreenOneForm A.h₁ A.h₂
 let W:=fun i z=>p i z+Γ z*n i z
 let h:=fun i j z=>actualNHScreenInverse A.a A.b A.c z i j
 let S:=originalNHNativeSymmetricDerivative A W
 let E:=originalNHNativeCovectorDerivative A p
 let Δ:=fun z=>∑i:Fin 2,∑j:Fin 2,h i j z*E i j z
 let a:=originalNHNativeNormSquare A W
 let Wv:=originalNHNativeRaised A W
 let divS:=fun b z=>∑i:Fin 2,∑j:Fin 2,h i j z*originalNHNativeTwoTensorDerivative A S i j b z
 let source:=actualNHScreenElectromagneticPotential A.ψ A.a A.b A.c A.ζ
 (∀z∈U,axisRead 1 z=0→(∑i:Fin 2,∑j:Fin 2,h i j z*S i j z)=0)→
 ∀x∈U,axisRead 1 x=0→
 let WG:=∑i:Fin 2,Wv i x*p i x
 let SW:=fun b=>∑i:Fin 2,Wv i x*S i b x
 (∀b:Fin 2,D b (fun z=>(Δ z-a z/Γ z)/2) x=divS b x-SW b/Γ x-source x*p b x+WG*W b x/(2*(Γ x)^2)) ∧
 (∑b:Fin 2,Wv b x*divS b x)=(∑b:Fin 2,Wv b x*D b Δ x)/2+source x*WG:=by
 intro D p n W h S E Δ a Wv divS source zero x hx ax WG SW
 let d:=originalNHNativeCovectorDerivative A
 let v:=originalNHNativeRaised A p
 let p₂:=originalNHNativeNormSquare A p
 let μ:=fun z=>1/(2*Γ z)
 let σ:=fun z=> -Δ z/2+(p₂ z-a z)/(4*Γ z)
 have gpos:=pos x hx ax
 have dΓ:DifferentiableAt ℝ Γ x:=(gs.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have diff(f:SpaceTimeModel→ℝ)(fs:ContDiffOn ℝ ∞ f U):DifferentiableAt ℝ f x:=(fs.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have ps(i:Fin 2):ContDiffOn ℝ ∞ (p i) U:=actual_chartPartial_smoothCoefficients Γ U op gs (actualNHScreenIx i)
 have ws(i:Fin 2):ContDiffOn ℝ ∞ (W i) U:=(ps i).add (gs.mul (A.screen_h_smooth i))
 have hs(i j:Fin 2):ContDiffOn ℝ ∞ (h i j) U:=A.screen_inverse_entries_smooth i j
 have derivSmooth(w:Fin 2→SpaceTimeModel→ℝ)(sm:∀i,ContDiffOn ℝ ∞ (w i) U)(i j:Fin 2):ContDiffOn ℝ ∞ (d w i j) U:=by
   change ContDiffOn ℝ ∞ (fun z=> D i (w j) z-∑k:Fin 2,actualNHScreenChristoffel A.a A.b A.c z k i j*w k z) U
   simp only [Fin.sum_univ_two]
   exact (actual_chartPartial_smoothCoefficients _ U op (sm j) _).sub (((A.screen_connection_smooth op 0 i j).mul (sm 0)).add ((A.screen_connection_smooth op 1 i j).mul (sm 1)))
 have es(i j:Fin 2):ContDiffOn ℝ ∞ (E i j) U:=derivSmooth p ps i j
 have ss(i j:Fin 2):ContDiffOn ℝ ∞ (S i j) U:=( (derivSmooth W ws i j).add (derivSmooth W ws j i)).div_const _
 have ns(w:Fin 2→SpaceTimeModel→ℝ)(sm:∀i,ContDiffOn ℝ ∞ (w i) U):ContDiffOn ℝ ∞ (originalNHNativeNormSquare A w) U:=by
   let row:=fun i j (z:SpaceTimeModel)=>h i j z*w i z*w j z
   have rs(i j:Fin 2):ContDiffOn ℝ ∞ (row i j) U:=((hs i j).mul (sm i)).mul (sm j)
   change ContDiffOn ℝ ∞ (fun z=>∑i:Fin 2,∑j:Fin 2,row i j z) U
   simp only [Fin.sum_univ_two];exact ((rs 0 0).add (rs 0 1)).add ((rs 1 0).add (rs 1 1))
 have ds:ContDiffOn ℝ ∞ Δ U:=by
   let row:=fun i j (z:SpaceTimeModel)=>h i j z*E i j z
   have rs(i j:Fin 2):ContDiffOn ℝ ∞ (row i j) U:=(hs i j).mul (es i j)
   change ContDiffOn ℝ ∞ (fun z=>∑i:Fin 2,∑j:Fin 2,row i j z) U
   simp only [Fin.sum_univ_two];exact ((rs 0 0).add (rs 0 1)).add ((rs 1 0).add (rs 1 1))
 have md:DifferentiableAt ℝ μ x:=by unfold μ;fun_prop (disch:=positivity)
 have da:DifferentiableAt ℝ a x:=diff _ (ns W ws)
 have dp₂:DifferentiableAt ℝ p₂ x:=diff _ (ns p ps)
 have dd:DifferentiableAt ℝ Δ x:=diff _ ds
 have sd:DifferentiableAt ℝ σ x:=by unfold σ;fun_prop (disch:=positivity)
 have shear(z:SpaceTimeModel)(hz:z∈U)(az:axisRead 1 z=0):∃K:ℝ,(∀i j,actualNHNativeScreenRicci A.a A.b A.c z i j=K*actualNHScreenCov A.a A.b A.c z i j) ∧
     K=Δ z/(2*Γ z)+(a z-p₂ z)/(4*(Γ z)^2)+source z ∧
     ∀i j,S i j z=E i j z+(W i z*W j z-p i z*p j z)/(2*Γ z)+σ z*actualNHScreenCov A.a A.b A.c z i j:=
   the_actual_sourcefree_charged_screen_and_solenoidal_density_give_the_same_gauss_curvature_and_the_whole_trace_free_material_shear_without_differentiating_a_chosen_curvature A op z hz az (einstein z hz az) (maxwell z hz az) Γ gs (pos z hz az) (zero z hz az)
 have component:=the_intrinsic_divergence_of_a_measured_tensor_on_the_true_horizon_differentiates_its_actual_hessian_dyads_and_metric_source_in_the_same_angular_plane A op x hx ax S E W p μ σ
    (fun i j=>diff _ (ss i j)) (fun i j=>diff _ (es i j)) (fun i=>diff _ (ws i)) (fun i=>diff _ (ps i)) md sd (by
        intro z hz az i j;obtain ⟨_,_,_,hit⟩:=shear z hz az;rw [hit];dsimp only [μ];ring)
 obtain ⟨K,ric,curv,_⟩:=shear x hx ax
 obtain ⟨K',ric',hes⟩:=the_actual_divergence_of_the_original_angular_density_hessian_is_the_gradient_of_its_own_laplacian_plus_the_original_screen_curvature_times_its_differential A op x hx
 have aa:A.a x≠0:=by
   intro zz;have q:=A.positive x hx;unfold gncScreenDet at q;rw [zz] at q;nlinarith [sq_nonneg (A.b x)]
 have kl:K'=K:=by
   have same:K'*A.a x=K*A.a x:=(ric' 0 0).symm.trans (ric 0 0)
   exact mul_right_cancel₀ aa same
 subst K'
 obtain ⟨esym,hess⟩:=hes Γ gs
 have normW:=the_same_original_screen_pays_the_derivative_of_its_own_drift_norm_its_material_advection_and_its_two_shear_legs_before_integrating A op x hx W (fun i=>diff _ (ws i))
 have normP:=the_same_original_screen_pays_the_derivative_of_its_own_drift_norm_its_material_advection_and_its_two_shear_legs_before_integrating A op x hx p (fun i=>diff _ (ps i))
 have ht:h 1 0 x=h 0 1 x:=rfl
 have sol:(∑i:Fin 2,∑j:Fin 2,h i j x*d W i j x)=0:=by
   have zz:=zero x hx ax
   change (∑i:Fin 2,∑j:Fin 2,h i j x*((d W i j x+d W j i x)/2))=0 at zz
   simp only [Fin.sum_univ_two,ht] at zz ⊢;linarith only [zz]
 have pv:(∑i:Fin 2,p i x*v i x)=p₂ x:=by simp only [v,p₂,originalNHNativeRaised,originalNHNativeNormSquare,Fin.sum_univ_two];ring
 have wag:(∑i:Fin 2,Wv i x*W i x)=a x:=by simp only [Wv,a,originalNHNativeRaised,originalNHNativeNormSquare,Fin.sum_univ_two];ring
 have wd:(∑i:Fin 2,p i x*Wv i x)=WG:=by simp only [WG,Fin.sum_univ_two];ring
 have derivs(b:Fin 2):D b μ x= -p b x/(2*(Γ x)^2) ∧
    D b σ x= -D b Δ x/2+(D b p₂ x-D b a x)/(4*Γ x)-(p₂ x-a x)*p b x/(4*(Γ x)^2) ∧
    D b (fun z=>(Δ z-a z/Γ z)/2) x=(D b Δ x-D b a x/Γ x+a x*p b x/(Γ x)^2)/2:=
    the_three_literal_scalar_terms_in_the_actual_degenerate_end_shear_have_their_angular_differentials_from_the_same_density_laplacian_and_two_norms x Γ Δ a p₂ dΓ dd da dp₂ gpos b
 have covb(b:Fin 2):(D b Δ x-D b a x/Γ x+a x*p b x/(Γ x)^2)/2=
       divS b x-SW b/Γ x-source x*p b x+WG*W b x/(2*(Γ x)^2):=by
   let DW:=∑i:Fin 2,Wv i x*d W i b x
   have gradAdv:(∑i:Fin 2,v i x*d p i b x)=D b p₂ x/2:=by
     have dn:D b p₂ x=2*∑i:Fin 2,v i x*d p b i x:=normP.1 b
     rw [dn];simp only [Fin.sum_univ_two];change v 0 x*E 0 b x+v 1 x*E 1 b x=2*(v 0 x*E b 0 x+v 1 x*E b 1 x)/2
     rw [show E b 0 x=E 0 b x from esym b 0 x hx,show E b 1 x=E 1 b x from esym b 1 x hx];ring
   have μW:(∑i:Fin 2,D i μ x*Wv i x)= -WG/(2*(Γ x)^2):=by
     rw [←wd];simp only [Fin.sum_univ_two,(derivs 0).1,(derivs 1).1];ring
   have μp:(∑i:Fin 2,D i μ x*v i x)= -p₂ x/(2*(Γ x)^2):=by
     rw [←pv];simp only [Fin.sum_univ_two,(derivs 0).1,(derivs 1).1];ring
   have hd:(∑i:Fin 2,∑j:Fin 2,h i j x*originalNHNativeTwoTensorDerivative A E i j b x)=D b Δ x+K*p b x:=hess b
   have calcDiv:divS b x=D b Δ x+K*p b x+(DW-Δ x*p b x-D b p₂ x/2)/(2*Γ x)-
         (WG*W b x-p₂ x*p b x)/(2*(Γ x)^2)+D b σ x:=by
     have raw:=component b
     change divS b x=_ at raw
     change divS b x=(∑i:Fin 2,∑j:Fin 2,h i j x*originalNHNativeTwoTensorDerivative A E i j b x)+
        (∑i:Fin 2,D i μ x*Wv i x)*W b x-(∑i:Fin 2,D i μ x*v i x)*p b x+
        μ x*((∑i:Fin 2,∑j:Fin 2,h i j x*d W i j x)*W b x+DW-Δ x*p b x-(∑i:Fin 2,v i x*d p i b x))+D b σ x at raw
     rw [raw,hd,μW,μp,sol,gradAdv];dsimp only [μ];ring
   exact actualNH_same_density_shear_divergence_cancellation (Γ x) K (source x) (a x) (p₂ x) (p b x) (D b Δ x) (D b a x) (D b p₂ x) (W b x) WG (SW b) DW (Δ x) (divS b x) (D b σ x) gpos calcDiv (normW.2.1 b) (derivs b).2.1 curv
 refine ⟨fun b=>(derivs b).2.2.trans (covb b),?_⟩
 have swe:(∑b:Fin 2,Wv b x*SW b)=(∑b:Fin 2,Wv b x*D b a x)/2:=by
   have q:=normW.2.2
   change (∑i:Fin 2,∑j:Fin 2,Wv i x*Wv j x*S i j x)=_ at q
   change (∑i:Fin 2,∑j:Fin 2,Wv i x*Wv j x*S i j x)=(∑i:Fin 2,Wv i x*D i a x)/2 at q
   simp only [SW,Fin.sum_univ_two] at q ⊢;linear_combination q
 have div(b:Fin 2):divS b x=(D b Δ x-D b a x/Γ x+a x*p b x/(Γ x)^2)/2+SW b/Γ x+source x*p b x-WG*W b x/(2*(Γ x)^2):=by
   linarith only [covb b]
 calc
  (∑b:Fin 2,Wv b x*divS b x)=(∑b:Fin 2,Wv b x*D b Δ x)/2-(∑b:Fin 2,Wv b x*D b a x)/(2*Γ x)+
    (a x)*(∑b:Fin 2,Wv b x*p b x)/(2*(Γ x)^2)+(∑b:Fin 2,Wv b x*SW b)/(Γ x)+
    source x*(∑b:Fin 2,Wv b x*p b x)-WG*(∑b:Fin 2,Wv b x*W b x)/(2*(Γ x)^2):=by
     simp only [div,Fin.sum_univ_two];ring
  _=_:=by rw [swe,wag];change _=_+source x*WG;change _-(∑b:Fin 2,Wv b x*D b a x)/(2*Γ x)+a x*WG/(2*(Γ x)^2)+((∑b:Fin 2,Wv b x*D b a x)/2)/(Γ x)+source x*WG-WG*a x/(2*(Γ x)^2)=_;ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_limiting_electrovac_angular_metric_and_one_solenoidal_positive_density_pay_both_the_exact_gradient_of_the_density_hamiltonian_and_the_drift_contraction_of_its_shear_divergence
