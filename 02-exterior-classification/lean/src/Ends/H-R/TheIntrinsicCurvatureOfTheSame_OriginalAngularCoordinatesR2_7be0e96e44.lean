import C30RSeatEndsTheActualPositiveTwoDimensionalMetricOfTheLimitingChargedHorizonHasItsOwnGaussCurvatureScalarInEveryEntryOfItsNativeRicciTensorR4
import C30RSeatEndsTheActualChargedHorizonScreenConnectionCommutesTwoCovariantDerivativesOfItsGenuineAngularCovectorWithItsOwnIntrinsicCurvatureR2
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive EMClassification.Tod4 EMClassification.WedgeEdge EMClassification.Tod3.StationaryRicci
noncomputable section
set_option maxHeartbeats 0

/-- In two dimensions the two independent endomorphism columns of the
physical curvature are fixed by the native Ricci tensor.  No constant
curvature or regularity of the scalar on a second chart is assumed. -/
theorem the_whole_curvature_of_the_same_two_dimensional_charged_screen_is_paid_by_its_actual_scalar_curvature
 {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(op:IsOpen U)(x:SpaceTimeModel)(hx:x∈U):
 ∃K:ℝ,(∀i j:Fin 2,actualNHNativeScreenRicci A.a A.b A.c x i j=K*actualNHScreenCov A.a A.b A.c x i j) ∧
 ∀a b i j:Fin 2,originalNHNativeCommutatorCurvature A a b i j x=
  K*((if a=i then actualNHScreenCov A.a A.b A.c x j b else 0)-
     (if a=j then actualNHScreenCov A.a A.b A.c x i b else 0)):=by
 let C:=fun a i j (u:SpaceTimeModel)=>actualNHScreenChristoffel A.a A.b A.c u a i j
 let g:=fun i j:Fin 2=>actualNHScreenCov A.a A.b A.c x i j
 obtain ⟨K,ric⟩:=every_true_native_two_dimensional_horizon_metric_has_a_single_physical_scalar_curvature_in_all_four_of_its_own_screen_Ricci_entries A op x hx
 have tors(k:Fin 2):C k 1 0=C k 0 1:=the_actual_horizon_screen_connection_has_zero_torsion_on_its_own_two_original_direction_labels A k 1 0
 have rr(b j:Fin 2):actualNHNativeScreenRicci A.a A.b A.c x b j=
    (if j=0 then -originalNHNativeCommutatorCurvature A 1 b 0 1 x else originalNHNativeCommutatorCurvature A 0 b 0 1 x):=by
   let L:=originalNHNativeAngularDerivative
   change ((∑k:Fin 2,L k (C k b j) x)-(∑k:Fin 2,L j (C k b k) x))+
     (∑k:Fin 2,∑l:Fin 2,(C k k l x*C l b j x-C k j l x*C l b k x))=_
   dsimp only [C] at tors
   have tp(k:Fin 2):actualNHScreenChristoffel A.a A.b A.c x k 1 0=actualNHScreenChristoffel A.a A.b A.c x k 0 1:=congrFun (tors k) x
   fin_cases b <;> fin_cases j <;> simp [originalNHNativeCommutatorCurvature,Fin.sum_univ_two,L,C,tors,tp] <;> ring
 have t(a b i j:Fin 2):originalNHNativeCommutatorCurvature A a b j i x= -originalNHNativeCommutatorCurvature A a b i j x:=by
   simp only [originalNHNativeCommutatorCurvature,Fin.sum_univ_two];ring
 have z(a b i:Fin 2):originalNHNativeCommutatorCurvature A a b i i x=0:=by linarith only [t a b i i]
 have r0(b:Fin 2):originalNHNativeCommutatorCurvature A 0 b 0 1 x=K*g b 1:=by simpa using (rr b 1).symm.trans (ric b 1)
 have r1(b:Fin 2):originalNHNativeCommutatorCurvature A 1 b 0 1 x= -(K*g b 0):=by
   have h:K*g b 0= -originalNHNativeCommutatorCurvature A 1 b 0 1 x:=by simpa using (ric b 0).symm.trans (rr b 0)
   linarith only [h]
 have gs(b j:Fin 2):g b j=g j b:=by fin_cases b <;> fin_cases j <;> rfl
 refine ⟨K,ric,?_⟩
 intro a b i j
 change originalNHNativeCommutatorCurvature A a b i j x=K*((if a=i then g j b else 0)-(if a=j then g i b else 0))
 fin_cases i <;> fin_cases j <;> fin_cases a <;>
   simp [z,t _ _ 0 1,r0,r1,gs b 0,gs b 1] <;> ring

/-- Contract the *actual* commutator against the true inverse metric.
For the gradient one-form this is the curvature term in div Hess Γ;
it holds for arbitrary smooth covectors in the same chart. -/
theorem contracting_the_same_genuine_angular_covector_commutator_pays_the_complete_intrinsic_curvature_term_in_the_divergence_of_its_native_derivative
 {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(op:IsOpen U)(x:SpaceTimeModel)(hx:x∈U):
 ∃K:ℝ,(∀i j:Fin 2,actualNHNativeScreenRicci A.a A.b A.c x i j=K*actualNHScreenCov A.a A.b A.c x i j) ∧
 ∀(w:Fin 2→SpaceTimeModel→ℝ), (∀i,ContDiffOn ℝ ∞ (w i) U)→∀b:Fin 2,
 let E:=originalNHNativeCovectorDerivative A w
 (∑i:Fin 2,∑j:Fin 2,actualNHScreenInverse A.a A.b A.c x i j*
  (originalNHNativeTwoTensorDerivative A E i b j x-originalNHNativeTwoTensorDerivative A E b i j x))=K*w b x:=by
 obtain ⟨K,ric,R⟩:=the_whole_curvature_of_the_same_two_dimensional_charged_screen_is_paid_by_its_actual_scalar_curvature A op x hx
 have det:gncScreenDet (A.a x) (A.b x) (A.c x)≠0:=(A.positive x hx).ne'
 refine ⟨K,ric,?_⟩
 intro w ws b E
 have eq(i j:Fin 2):originalNHNativeTwoTensorDerivative A E i b j x-originalNHNativeTwoTensorDerivative A E b i j x= -(∑m:Fin 2,originalNHNativeCommutatorCurvature A m j i b x*w m x):=
    the_same_original_smooth_screen_connection_commutes_two_covariant_derivatives_of_any_actual_smooth_one_form_with_its_native_Riemann_curvature A op w ws x hx i b j
 simp only [eq,R,Fin.sum_univ_two]
 fin_cases b <;> simp [actualNHScreenInverse,actualNHScreenCov] <;> field_simp [det] <;> unfold gncScreenDet <;> ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_whole_curvature_of_the_same_two_dimensional_charged_screen_is_paid_by_its_actual_scalar_curvature
#print axioms EMClassification.C30RSeatEnds.contracting_the_same_genuine_angular_covector_commutator_pays_the_complete_intrinsic_curvature_term_in_the_divergence_of_its_native_derivative
