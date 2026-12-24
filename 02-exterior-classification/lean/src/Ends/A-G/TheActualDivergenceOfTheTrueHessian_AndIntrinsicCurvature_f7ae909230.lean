import C30RSeatEndsTheInverseOfTheActualPositiveChargedScreenIsParallelAndItsOriginalTraceCommutesWithTheGenuineAngularCovariantDerivative
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive EMClassification.Tod4 EMClassification.WedgeEdge EMClassification.Tod3.StationaryRicci
noncomputable section
set_option maxHeartbeats 0

/-- Divergence of the genuine covariant Hessian of any smooth scalar on the
same horizon screen. The Laplacian uses the actual inverse metric before
differentiation; the curvature is the scalar of that very metric, not a
second prescribed function or an assumed Ricci-commutation rule. -/
theorem the_actual_divergence_of_the_original_angular_density_hessian_is_the_gradient_of_its_own_laplacian_plus_the_original_screen_curvature_times_its_differential
 {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(op:IsOpen U)(x:SpaceTimeModel)(hx:x∈U):
 ∃K:ℝ,(∀i j:Fin 2,actualNHNativeScreenRicci A.a A.b A.c x i j=K*actualNHScreenCov A.a A.b A.c x i j) ∧
 ∀(f:SpaceTimeModel→ℝ), ContDiffOn ℝ ∞ f U→
 let w:=fun i:Fin 2=>originalNHNativeAngularDerivative i f
 let E:=originalNHNativeCovectorDerivative A w
 let h:=fun i j z=>actualNHScreenInverse A.a A.b A.c z i j
 let Δ:=fun z=>∑i:Fin 2,∑j:Fin 2,h i j z*E i j z
 (∀i j:Fin 2,∀z∈U,E i j z=E j i z) ∧ ∀b:Fin 2,
  (∑i:Fin 2,∑j:Fin 2,h i j x*originalNHNativeTwoTensorDerivative A E i j b x)=
  originalNHNativeAngularDerivative b Δ x+K*w b x:=by
 obtain ⟨K,ric,comm⟩:=contracting_the_same_genuine_angular_covector_commutator_pays_the_complete_intrinsic_curvature_term_in_the_divergence_of_its_native_derivative A op x hx
 refine ⟨K,ric,?_⟩
 intro f fs w E h Δ
 let D:=originalNHNativeAngularDerivative
 let C:=fun k i j z=>actualNHScreenChristoffel A.a A.b A.c z k i j
 have ws(i:Fin 2):ContDiffOn ℝ ∞ (w i) U:=actual_chartPartial_smoothCoefficients _ U op fs (actualNHScreenIx i)
 have ds(i j:Fin 2):ContDiffOn ℝ ∞ (D i (w j)) U:=actual_chartPartial_smoothCoefficients _ U op (ws j) (actualNHScreenIx i)
 have cs(k i j:Fin 2):ContDiffOn ℝ ∞ (C k i j) U:=A.screen_connection_smooth op k i j
 have es(i j:Fin 2):ContDiffOn ℝ ∞ (E i j) U:=by
   change ContDiffOn ℝ ∞ (fun z=> D i (w j) z-∑k:Fin 2,C k i j z*w k z) U
   simp only [Fin.sum_univ_two]
   exact (ds i j).sub (((cs 0 i j).mul (ws 0)).add ((cs 1 i j).mul (ws 1)))
 have ec(i j:Fin 2):DifferentiableAt ℝ (E i j) x:=((es i j).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have sym(i j:Fin 2)(z:SpaceTimeModel)(hz:z∈U):E i j z=E j i z:=by
   have partials:D i (w j) z=D j (w i) z:=
     EMClassification.Tod3.RestHarmonic.rest_scalar_second_derivatives_commute _ z ((fs.contDiffAt (op.mem_nhds hz)).of_le (by simp)) _ _
   have conn(k:Fin 2):C k i j z=C k j i z:=congrFun (the_actual_horizon_screen_connection_has_zero_torsion_on_its_own_two_original_direction_labels A k i j) z
   change D i (w j) z-∑k:Fin 2,C k i j z*w k z=D j (w i) z-∑k:Fin 2,C k j i z*w k z
   simp only [partials,conn]
 have esym(i j:Fin 2):E i j=ᶠ[𝓝 x]E j i:=by filter_upwards [op.mem_nhds hx] with z hz using sym i j z hz
 have ed(i j b:Fin 2):originalNHNativeTwoTensorDerivative A E i j b x=originalNHNativeTwoTensorDerivative A E i b j x:=by
   have se:D i (E j b) x=D i (E b j) x:=by unfold D originalNHNativeAngularDerivative chartPartial;rw [(esym j b).fderiv_eq]
   change D i (E j b) x-∑k:Fin 2,(C k i j x*E k b x+C k i b x*E j k x)=D i (E b j) x-∑k:Fin 2,(C k i b x*E k j x+C k i j x*E b k x)
   rw [se]
   congr 1
   apply Finset.sum_congr rfl; intro k _
   rw [sym k b x hx,sym j k x hx,add_comm]
 refine ⟨sym,?_⟩; intro b
 have tr:=taking_the_trace_in_the_same_charged_horizon_screen_commutes_with_the_actual_covariant_derivative A op x hx E ec b
 have cr:=comm w ws b
 change D b Δ x=∑i:Fin 2,∑j:Fin 2,h i j x*originalNHNativeTwoTensorDerivative A E b i j x at tr
 change (∑i:Fin 2,∑j:Fin 2,h i j x*(originalNHNativeTwoTensorDerivative A E i b j x-originalNHNativeTwoTensorDerivative A E b i j x))=K*w b x at cr
 change (∑i:Fin 2,∑j:Fin 2,h i j x*originalNHNativeTwoTensorDerivative A E i j b x)=D b Δ x+K*w b x
 rw [tr,←cr];simp only [Fin.sum_univ_two];rw [ed 0 0 b,ed 0 1 b,ed 1 0 b,ed 1 1 b];ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_divergence_of_the_original_angular_density_hessian_is_the_gradient_of_its_own_laplacian_plus_the_original_screen_curvature_times_its_differential
