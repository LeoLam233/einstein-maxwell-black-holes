import C30RSeatEndsTheExactVolumeOfTheActualChargedHorizonMetricDifferentiatesToItsOwnConnectionTraceAndConvertsEveryPhysicalVectorDivergenceToTheUnweightedLocalFluxR2
import C30RSeatEndsTheActualChargedNearHorizonEquationsAndOneSolenoidalPositiveDensityGiveTheDivergenceOfItsShearAndTheCompleteMaterialDriftContractionWithoutAPrescribedCurvatureDerivativeR3
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive EMClassification.Tod4 EMClassification.WedgeEdge EMClassification.Tod3.StationaryRicci
noncomputable section
set_option maxHeartbeats 0

private theorem real_flux_sum_product (p q:Fin 2→SpaceTimeModel→ℝ)(x:SpaceTimeModel)
 (pd:∀i,DifferentiableAt ℝ (p i) x)(qd:∀i,DifferentiableAt ℝ (q i) x)(a:Fin 2):
 originalNHNativeAngularDerivative a (fun z=>∑i:Fin 2,p i z*q i z) x=
  ∑i:Fin 2,(originalNHNativeAngularDerivative a (p i) x*q i x+p i x*originalNHNativeAngularDerivative a (q i) x):=by
 have dp:=(((pd 0).hasFDerivAt.mul (qd 0).hasFDerivAt).add ((pd 1).hasFDerivAt.mul (qd 1).hasFDerivAt)).fderiv
 simp only [Fin.sum_univ_two,originalNHNativeAngularDerivative,chartPartial]
 rw [show fderiv ℝ (fun z=>p 0 z*q 0 z+p 1 z*q 1 z) x=_ from dp]
 simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul];ring

/-- The derivative of the raised covector is taken using the very same
inverse of the physical screen. In particular the flux identity later
used on a chart is for its actual volume density. -/
theorem the_true_measured_divergence_of_an_original_raised_screen_one_form_is_its_own_unweighted_coordinate_flux
 {O:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData O)(op:IsOpen O)(x:SpaceTimeModel)(hx:x∈O)
 (w:Fin 2→SpaceTimeModel→ℝ)(wd:∀i,DifferentiableAt ℝ (w i) x):
 let D:=originalNHNativeAngularDerivative
 let h:=fun i j (z:SpaceTimeModel)=>actualNHScreenInverse A.a A.b A.c z i j
 let C:=fun k i j=>actualNHScreenChristoffel A.a A.b A.c x k i j
 let v:=originalNHNativeRaised A w
 let d:=originalNHNativeCovectorDerivative A w
 let ρ:=actualNHScreenDensity A.a A.b A.c
 (∀j,DifferentiableAt ℝ (v j) x) ∧
 (∀i j,D i (v j) x=(∑k:Fin 2,h j k x*d i k x)-(∑k:Fin 2,C j i k*v k x)) ∧
 (∑i:Fin 2,D i (fun z=>ρ z*v i z) x)=ρ x*(∑i:Fin 2,∑j:Fin 2,h i j x*d i j x):=by
 intro D h C v d ρ
 have hd(i j:Fin 2):DifferentiableAt ℝ (h i j) x:=((A.screen_inverse_entries_smooth i j).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have vd(j:Fin 2):DifferentiableAt ℝ (v j) x:=by
   change DifferentiableAt ℝ (fun z=>∑k:Fin 2,h j k z*w k z) x
   simp only [Fin.sum_univ_two];exact ((hd j 0).mul (wd 0)).add ((hd j 1).mul (wd 1))
 have dh(i j k:Fin 2):D i (h j k) x= -(∑l:Fin 2,(C j i l*h l k x+C k i l*h j l x)):=
   the_same_charged_screen_produces_the_angular_derivative_of_each_of_its_own_inverse_metric_slots A op x hx i j k
 have dv(i j:Fin 2):D i (v j) x=(∑k:Fin 2,h j k x*d i k x)-(∑k:Fin 2,C j i k*v k x):=by
   change D i (fun z=>∑k:Fin 2,h j k z*w k z) x=_
   rw [show D i (fun z=>∑k:Fin 2,h j k z*w k z) x=_ from real_flux_sum_product (h j) w x (hd j) wd i]
   simp only [dh,d,v,originalNHNativeCovectorDerivative,originalNHNativeRaised,Fin.sum_univ_two,D,C,h]
   ring
 refine ⟨vd,dv,?_⟩
 have dens:=(the_measured_volume_density_of_the_true_electrovac_horizon_screen_owns_its_trace_connection_and_converts_each_real_angular_vector_divergence_into_a_local_flux A op x hx).2 v vd
 change (∑i:Fin 2,D i (fun z=>ρ z*v i z) x)=ρ x*(∑i:Fin 2,(D i (v i) x+(∑k:Fin 2,C k i k)*v i x)) at dens
 rw [dens]
 have sym(k i j:Fin 2):C k i j=C k j i:=by
   unfold C actualNHScreenChristoffel
   congr 1
   apply Finset.sum_congr rfl
   intro l _
   unfold actualNHActualScreenLowerConnection
   rw [show (fun z=>actualNHScreenCov A.a A.b A.c z i j)=(fun z=>actualNHScreenCov A.a A.b A.c z j i) by
      fin_cases i <;> fin_cases j <;> rfl]
   ring
 simp only [dv,Fin.sum_univ_two,sym 0 1 0,sym 1 1 0];ring

/-- With a physical covariant tensor S and covector w, the genuine flux of
S(w-sharp,·) differentiates S and w with their actual screen connection. -/
theorem the_angular_flux_of_a_true_screen_tensor_applied_to_the_same_raised_material_drift_differentiates_both_genuine_factors
 {O:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData O)(op:IsOpen O)(x:SpaceTimeModel)(hx:x∈O)
 (w:Fin 2→SpaceTimeModel→ℝ)(wd:∀i,DifferentiableAt ℝ (w i) x)
 (S:Fin 2→Fin 2→SpaceTimeModel→ℝ)(sd:∀i j,DifferentiableAt ℝ (S i j) x):
 let D:=originalNHNativeAngularDerivative
 let h:=fun i j (z:SpaceTimeModel)=>actualNHScreenInverse A.a A.b A.c z i j
 let v:=originalNHNativeRaised A w
 let d:=originalNHNativeCovectorDerivative A w
 let ds:=originalNHNativeTwoTensorDerivative A S
 let Q:=fun j (z:SpaceTimeModel)=>∑k:Fin 2,S j k z*v k z
 let ρ:=actualNHScreenDensity A.a A.b A.c
 (∀j,DifferentiableAt ℝ (Q j) x) ∧
 (∑i:Fin 2,D i (fun z=>ρ z*originalNHNativeRaised A Q i z) x)=ρ x*
 ((∑k:Fin 2,v k x*(∑i:Fin 2,∑j:Fin 2,h i j x*ds i j k x))+
  ∑i:Fin 2,∑j:Fin 2,∑k:Fin 2,∑l:Fin 2,h i j x*S j k x*h k l x*d i l x):=by
 intro D h v d ds Q ρ
 let C:=fun k i j=>actualNHScreenChristoffel A.a A.b A.c x k i j
 obtain ⟨vd,dv,_⟩:=the_true_measured_divergence_of_an_original_raised_screen_one_form_is_its_own_unweighted_coordinate_flux A op x hx w wd
 have qd(j:Fin 2):DifferentiableAt ℝ (Q j) x:=by
   change DifferentiableAt ℝ (fun z=>∑k:Fin 2,S j k z*v k z) x
   simp only [Fin.sum_univ_two];exact ((sd j 0).mul (vd 0)).add ((sd j 1).mul (vd 1))
 have cov(i j:Fin 2):originalNHNativeCovectorDerivative A Q i j x=
   ∑k:Fin 2,(ds i j k x*v k x+S j k x*(∑l:Fin 2,h k l x*d i l x)):=by
   change D i (fun z=>∑k:Fin 2,S j k z*v k z) x-(∑l:Fin 2,C l i j*Q l x)=_
   rw [show D i (fun z=>∑k:Fin 2,S j k z*v k z) x=_ from real_flux_sum_product (S j) v x (sd j) vd i]
   have deriv(k:Fin 2):D i (v k) x=(∑l:Fin 2,h k l x*d i l x)-(∑l:Fin 2,C k i l*v l x):=dv i k
   simp only [deriv,ds,originalNHNativeTwoTensorDerivative,Q,C,D,Fin.sum_univ_two];ring
 have div:=(the_true_measured_divergence_of_an_original_raised_screen_one_form_is_its_own_unweighted_coordinate_flux A op x hx Q qd).2.2
 refine ⟨qd,?_⟩
 change (∑i:Fin 2,D i (fun z=>ρ z*originalNHNativeRaised A Q i z) x)=ρ x*(∑i:Fin 2,∑j:Fin 2,h i j x*originalNHNativeCovectorDerivative A Q i j x) at div
 rw [div];simp only [cov,Fin.sum_univ_two];ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_measured_divergence_of_an_original_raised_screen_one_form_is_its_own_unweighted_coordinate_flux
#print axioms EMClassification.C30RSeatEnds.the_angular_flux_of_a_true_screen_tensor_applied_to_the_same_raised_material_drift_differentiates_both_genuine_factors
