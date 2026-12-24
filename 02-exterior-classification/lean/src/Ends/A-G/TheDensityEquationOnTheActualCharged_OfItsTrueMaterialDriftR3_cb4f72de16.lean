import C30RSeatEndsTheTruePositiveDensityAndGenuineEinsteinMaxwellFieldsOnTheOriginalAngularScreenProduceTheCovariantSymmetricDerivativeOfTheirOwnMaterialDriftR3
import C30RSeatEndsTheActualDivergenceOfTheTrueHessianOfTheSameSmoothAngularDensityOnTheChargedScreenEqualsItsOwnLaplacianGradientAndIntrinsicCurvature
import C30RSeatEndsDifferentiatingTheTrueSquaredAngularNormOfTheElectrovacDriftPaysItsMaterialAdvectionAndTheExactDoubleContractionOfItsShearOnTheSameScreenR2
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive EMClassification.Tod4 EMClassification.WedgeEdge EMClassification.Tod3.StationaryRicci
noncomputable section
set_option maxHeartbeats 0

theorem actual_covector_shear_uses_the_native_screen_connection_of_the_same_density
 {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(W:Fin 2→SpaceTimeModel→ℝ)(x:SpaceTimeModel)(i j:Fin 2):
 originalNHNativeSymmetricDerivative A W i j x=originalNHSymmetricConnection A W x i j:=by
 have sym(k:Fin 2):actualNHScreenChristoffel A.a A.b A.c x k j i=actualNHScreenChristoffel A.a A.b A.c x k i j:=congrFun (the_actual_horizon_screen_connection_has_zero_torsion_on_its_own_two_original_direction_labels A k j i) x
 simp only [originalNHNativeSymmetricDerivative,originalNHNativeCovectorDerivative,originalNHSymmetricConnection,originalNHNativeAngularDerivative,originalNHScreenGradient,Fin.sum_univ_two,sym]
 ring

/-- The written Einstein and Maxwell equations of this very tensor pair
together with the true divergence equation for Γ pay the full curvature
and density-source formulas in arbitrary native angular coordinates. -/
theorem the_actual_sourcefree_charged_screen_and_solenoidal_density_give_the_same_gauss_curvature_and_the_whole_trace_free_material_shear_without_differentiating_a_chosen_curvature
 {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(o:IsOpen U)(x:SpaceTimeModel)(xin:x∈U)
 (axis:axisRead 1 x=0)(Einstein:∀i j,ricci A.metric x i j=2*emStress A.metric A.field x i j)
 (Maxwell:∀i j k,exteriorDerivative (hodgeTwo A.metric A.field) x i j k=0)
 (Γ:SpaceTimeModel→ℝ)(smooth:ContDiffOn ℝ ∞ Γ U)(pos:0<Γ x):
 let p:=fun i=>originalNHNativeAngularDerivative i Γ
 let nn:=actualNHScreenOneForm A.h₁ A.h₂;let W:=fun i z=>p i z+Γ z*nn i z
 let h:=fun i j=>actualNHScreenInverse A.a A.b A.c x i j
 let g:=actualNHScreenCov A.a A.b A.c x
 let S:=originalNHNativeSymmetricDerivative A W;let E:=originalNHNativeCovectorDerivative A p
 let Δ:=∑i:Fin 2,∑j:Fin 2,h i j*E i j x
 let a:=originalNHNativeNormSquare A W x;let p₂:=originalNHNativeNormSquare A p x
 let P:=actualNHScreenElectromagneticPotential A.ψ A.a A.b A.c A.ζ x
 (∑i:Fin 2,∑j:Fin 2,h i j*S i j x)=0→
 ∃K:ℝ,(∀i j,actualNHNativeScreenRicci A.a A.b A.c x i j=K*g i j) ∧
 K=Δ/(2*Γ x)+(a-p₂)/(4*(Γ x)^2)+P ∧
 ∀i j:Fin 2,S i j x=E i j x+(W i x*W j x-p i x*p j x)/(2*Γ x)+
   (-Δ/2+(p₂-a)/(4*Γ x))*g i j:=by
 intro p nn W h g S E Δ a p₂ P zero
 obtain ⟨K,ric,curv⟩:=the_actual_divergence_of_the_original_angular_density_hessian_is_the_gradient_of_its_own_laplacian_plus_the_original_screen_curvature_times_its_differential A o x xin
 have es:=((curv Γ smooth).1)
 have same(i j:Fin 2):originalNHSymmetricConnection A p x i j=E i j x:=by
   rw [←actual_covector_shear_uses_the_native_screen_connection_of_the_same_density]
   change (E i j x+E j i x)/2=E i j x
   have e:E j i x=E i j x:=es j i x xin
   rw [e];ring
 have trueShear:=the_actual_covariant_symmetric_derivative_of_the_true_electrovac_drift_is_the_hessian_and_energy_of_its_own_positive_density A o x xin axis Einstein Maxwell Γ smooth pos
 have ids(i j:Fin 2):S i j x=E i j x+(W i x*W j x-p i x*p j x)/(2*Γ x)+(P-K)*Γ x*g i j:=by
   have hh:=trueShear i j
   change originalNHSymmetricConnection A W x i j=originalNHSymmetricConnection A p x i j+(W i x*W j x-p i x*p j x)/(2*Γ x)+Γ x*(P*g i j-actualNHNativeScreenRicci A.a A.b A.c x i j) at hh
   change originalNHNativeSymmetricDerivative A W i j x=_
   rw [actual_covector_shear_uses_the_native_screen_connection_of_the_same_density,hh,same,ric]
   change _=_+(P-K)*Γ x*g i j
   ring
 have det:gncScreenDet (A.a x) (A.b x) (A.c x)≠0:=(A.positive x xin).ne'
 have dimension:(∑i:Fin 2,∑j:Fin 2,h i j*g i j)=2:=by
   simp [h,g,actualNHScreenInverse,actualNHScreenCov,Fin.sum_univ_two]
   field_simp [det];unfold gncScreenDet;ring
 have trace:0=Δ+(a-p₂)/(2*Γ x)+(P-K)*Γ x*2:=by
   calc
    0=∑i:Fin 2,∑j:Fin 2,h i j*S i j x:=zero.symm
    _=Δ+(a-p₂)/(2*Γ x)+(P-K)*Γ x*(∑i:Fin 2,∑j:Fin 2,h i j*g i j):=by
      simp only [ids,Δ,a,p₂,originalNHNativeNormSquare,h,Fin.sum_univ_two]
      ring
    _=_:=by rw [dimension]
 have cv:K=Δ/(2*Γ x)+(a-p₂)/(4*(Γ x)^2)+P:=by
   field_simp [pos.ne'] at trace ⊢
   nlinarith only [trace]
 have src:(P-K)*Γ x= -Δ/2+(p₂-a)/(4*Γ x):=by rw [cv];field_simp [pos.ne'] <;> ring
 exact ⟨K,ric,cv,fun i j=>by rw [ids,src]⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_sourcefree_charged_screen_and_solenoidal_density_give_the_same_gauss_curvature_and_the_whole_trace_free_material_shear_without_differentiating_a_chosen_curvature
