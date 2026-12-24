import C30RSeatEndsTheIntrinsicCurvatureOfTheSameChargedHorizonScreenComputesTheActualContractedSecondDerivativeCommutatorInItsOriginalAngularCoordinatesR2
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive EMClassification.Tod4 EMClassification.WedgeEdge EMClassification.Tod3.StationaryRicci
noncomputable section
set_option maxHeartbeats 0

private theorem angular_sum_product (p q:Fin 2→SpaceTimeModel→ℝ)(x:SpaceTimeModel)
 (pd:∀i,DifferentiableAt ℝ (p i) x)(qd:∀i,DifferentiableAt ℝ (q i) x)(a:Fin 2):
 originalNHNativeAngularDerivative a (fun z=>∑i:Fin 2,p i z*q i z) x=
  ∑i:Fin 2,(originalNHNativeAngularDerivative a (p i) x*q i x+p i x*originalNHNativeAngularDerivative a (q i) x):=by
 have dp:=(((pd 0).hasFDerivAt.mul (qd 0).hasFDerivAt).add ((pd 1).hasFDerivAt.mul (qd 1).hasFDerivAt)).fderiv
 simp only [Fin.sum_univ_two,originalNHNativeAngularDerivative,chartPartial]
 rw [show fderiv ℝ (fun z=>p 0 z*q 0 z+p 1 z*q 1 z) x=_ from dp]
 simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul];ring

/-- Metric compatibility of the native Christoffels, derived directly by
lowering their upper index using the original screen determinant. -/
theorem the_original_charged_screen_metric_is_parallel_in_its_own_material_angular_coordinates
 {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(x:SpaceTimeModel)(hx:x∈U)(a i j:Fin 2):
 let g:=fun m n (v:SpaceTimeModel)=>actualNHScreenCov A.a A.b A.c v m n
 let C:=fun k m n (v:SpaceTimeModel)=>actualNHScreenChristoffel A.a A.b A.c v k m n
 originalNHNativeAngularDerivative a (g i j) x=∑k:Fin 2,(g k j x*C k a i x+g i k x*C k a j x):=by
 intro g C
 let D:=originalNHNativeAngularDerivative
 let low:=fun k m n=>actualNHActualScreenLowerConnection A.a A.b A.c x k m n
 have sym(m n:Fin 2):g m n=g n m:=by fin_cases m <;> fin_cases n <;> rfl
 have lower(k m n:Fin 2):g k 0 x*C 0 m n x+g k 1 x*C 1 m n x=low k m n/2:=by
   have det:gncScreenDet (A.a x) (A.b x) (A.c x)≠0:=(A.positive x hx).ne'
   let L:=fun k:Fin 2=>low k m n
   change g k 0 x*((∑l:Fin 2,actualNHScreenInverse A.a A.b A.c x 0 l*L l)/2)+g k 1 x*((∑l:Fin 2,actualNHScreenInverse A.a A.b A.c x 1 l*L l)/2)=L k/2
   fin_cases k <;> simp [g,actualNHScreenCov,actualNHScreenInverse,Fin.sum_univ_two] <;> field_simp [det] <;> unfold gncScreenDet <;> ring
 have lr:=lower j a i;have rr:=lower i a j
 have lo:low j a i+low i a j=2*D a (g i j) x:=by
   change (D a (g j i) x+D i (g j a) x-D j (g a i) x)+(D a (g i j) x+D j (g i a) x-D i (g a j) x)=_
   rw [sym j i,sym a i,sym a j];ring
 rw [Fin.sum_univ_two,congrFun (sym 0 j) x,congrFun (sym 1 j) x]
 change D a (g i j) x=_
 linarith only [lr,rr,lo]

/-- Differentiate g·g⁻¹ = Id in its original angular chart and contract
back with that same inverse. No separate inverse metric derivative field. -/
theorem the_same_charged_screen_produces_the_angular_derivative_of_each_of_its_own_inverse_metric_slots
 {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(op:IsOpen U)(x:SpaceTimeModel)(hx:x∈U)(a i j:Fin 2):
 let h:=fun m n (v:SpaceTimeModel)=>actualNHScreenInverse A.a A.b A.c v m n
 let C:=fun k m n (v:SpaceTimeModel)=>actualNHScreenChristoffel A.a A.b A.c v k m n
 originalNHNativeAngularDerivative a (h i j) x= -(∑l:Fin 2,(C i a l x*h l j x+C j a l x*h i l x)):=by
 intro h C
 let D:=originalNHNativeAngularDerivative
 let g:=fun m n (v:SpaceTimeModel)=>actualNHScreenCov A.a A.b A.c v m n
 have inv(r k:Fin 2)(z:SpaceTimeModel)(hz:z∈U): (∑m:Fin 2,g r m z*h m k z)=(if r=k then 1 else 0):=by
   have det:gncScreenDet (A.a z) (A.b z) (A.c z)≠0:=(A.positive z hz).ne'
   fin_cases r <;> fin_cases k <;> simp [g,h,actualNHScreenCov,actualNHScreenInverse,Fin.sum_univ_two] <;> field_simp [det] <;> unfold gncScreenDet <;> ring
 have invL(r k:Fin 2):(∑m:Fin 2,h r m x*g m k x)=(if r=k then 1 else 0):=by
   have det:gncScreenDet (A.a x) (A.b x) (A.c x)≠0:=(A.positive x hx).ne'
   fin_cases r <;> fin_cases k <;> simp [g,h,actualNHScreenCov,actualNHScreenInverse,Fin.sum_univ_two] <;> field_simp [det] <;> unfold gncScreenDet <;> ring
 have gd(r k:Fin 2):DifferentiableAt ℝ (g r k) x:=((A.screen_entries_smooth r k).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have hd(r k:Fin 2):DifferentiableAt ℝ (h r k) x:=((A.screen_inverse_entries_smooth r k).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have zero(r:Fin 2):(∑k:Fin 2,(D a (g r k) x*h k j x+g r k x*D a (h k j) x))=0:=by
   rw [←angular_sum_product (g r) (fun k=>h k j) x (gd r) (fun k=>hd k j) a]
   have eq:(fun z=>∑m:Fin 2,g r m z*h m j z)=ᶠ[𝓝 x](fun _=>if r=j then 1 else 0):=by
     filter_upwards [op.mem_nhds hx] with z hz using inv r j z hz
   unfold originalNHNativeAngularDerivative chartPartial
   rw [eq.fderiv_eq];simp
 let T:=fun k:Fin 2=>D a (h k j) x+∑l:Fin 2,(C k a l x*h l j x+C j a l x*h k l x)
 have comp(r k:Fin 2):D a (g r k) x=∑m:Fin 2,(g m k x*C m a r x+g r m x*C m a k x):=
   the_original_charged_screen_metric_is_parallel_in_its_own_material_angular_coordinates A x hx a r k
 have vanish(r:Fin 2):(∑k:Fin 2,g r k x*T k)=0:=by
   calc
    _=(∑k:Fin 2,(D a (g r k) x*h k j x+g r k x*D a (h k j) x))+
      (∑l:Fin 2,C j a l x*(∑k:Fin 2,g r k x*h k l x))-
      (∑l:Fin 2,C l a r x*(∑k:Fin 2,g l k x*h k j x)):=by simp only [T,comp,Fin.sum_univ_two];ring
    _=0:=by simp [zero,inv _ _ x hx]
 have sums:T i=∑r:Fin 2,h i r x*(∑k:Fin 2,g r k x*T k):=by
   calc
    _=∑k:Fin 2,(∑r:Fin 2,h i r x*g r k x)*T k:=by simp [invL]
    _=_:=by simp only [Fin.sum_univ_two];ring
 simp only [vanish,mul_zero,Finset.sum_const_zero] at sums
 change D a (h i j) x=_
 linarith only [sums]

/-- The original trace uses the derivative of the measured angular inverse;
the two connection terms are paid here for any genuine differentiable tensor. -/
theorem taking_the_trace_in_the_same_charged_horizon_screen_commutes_with_the_actual_covariant_derivative
 {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(op:IsOpen U)(x:SpaceTimeModel)(hx:x∈U)
 (S:Fin 2→Fin 2→SpaceTimeModel→ℝ)(sd:∀i j,DifferentiableAt ℝ (S i j) x)(a:Fin 2):
 let h:=fun m n (v:SpaceTimeModel)=>actualNHScreenInverse A.a A.b A.c v m n
 originalNHNativeAngularDerivative a (fun z=>∑i:Fin 2,∑j:Fin 2,h i j z*S i j z) x=
  ∑i:Fin 2,∑j:Fin 2,h i j x*originalNHNativeTwoTensorDerivative A S a i j x:=by
 intro h
 let D:=originalNHNativeAngularDerivative
 let C:=fun k m n (v:SpaceTimeModel)=>actualNHScreenChristoffel A.a A.b A.c v k m n
 have hd(i j:Fin 2):DifferentiableAt ℝ (h i j) x:=((A.screen_inverse_entries_smooth i j).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 let row:=fun i (z:SpaceTimeModel)=>∑j:Fin 2,h i j z*S i j z
 have dr(i:Fin 2):DifferentiableAt ℝ (row i) x:=by
   change DifferentiableAt ℝ (fun z=>∑j:Fin 2,h i j z*S i j z) x
   simp only [Fin.sum_univ_two];exact ((hd i 0).mul (sd i 0)).add ((hd i 1).mul (sd i 1))
 have ds(i:Fin 2):D a (row i) x=∑j:Fin 2,(D a (h i j) x*S i j x+h i j x*D a (S i j) x):=
    angular_sum_product (h i) (S i) x (hd i) (sd i) a
 have dsum:D a (fun z=>∑i:Fin 2,row i z) x=D a (row 0) x+D a (row 1) x:=by
   simp only [Fin.sum_univ_two]
   change fderiv ℝ (fun z=>row 0 z+row 1 z) x _=_
   rw [show fderiv ℝ (fun z=>row 0 z+row 1 z) x=_ from ((dr 0).hasFDerivAt.add (dr 1).hasFDerivAt).fderiv];rfl
 have deriv(i j:Fin 2):D a (h i j) x= -(∑l:Fin 2,(C i a l x*h l j x+C j a l x*h i l x)):=
    the_same_charged_screen_produces_the_angular_derivative_of_each_of_its_own_inverse_metric_slots A op x hx a i j
 change D a (fun z=>∑i:Fin 2,row i z) x=_
 rw [dsum,ds,ds]
 simp only [deriv,originalNHNativeTwoTensorDerivative,Fin.sum_univ_two,C,D];ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_charged_screen_metric_is_parallel_in_its_own_material_angular_coordinates
#print axioms EMClassification.C30RSeatEnds.the_same_charged_screen_produces_the_angular_derivative_of_each_of_its_own_inverse_metric_slots
#print axioms EMClassification.C30RSeatEnds.taking_the_trace_in_the_same_charged_horizon_screen_commutes_with_the_actual_covariant_derivative
