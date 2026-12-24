import C30RSeatEndsTheTruePositiveHorizonMetricInItsOwnGaussianAngularCoordinatesGivesAnExplicitSmoothOrthonormalCoframeAndItsOneRealConnectionFormR3
open Set Filter Function Matrix
open scoped Topology Manifold BigOperators ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "D" => originalNHNativeAngularDerivative

/-- The original Levi--Civita one-form in the positive native frame is closed
at every flat point.  No neighbourhood away from the physical angular plane
is asserted flat. -/
theorem the_true_original_screen_has_closed_native_rotation_form_at_each_actual_flat_angular_point
 {U:Set E}(A:ActualSmoothNHWrittenData U)(op:IsOpen U)(pos:∀z∈U,0<A.a z)(x:E)(hx:x∈U)
 (flat:actualNHNativeScreenRicci A.a A.b A.c x 0 0=0):
 let om:=originalAngularOrthonormalConnection A
 D 0 (om 1) x=D 1 (om 0) x:=by
 intro om
 let e:=originalAngularOrthonormalCovectorZero A
 let f:=originalAngularOrthonormalCovectorOne A
 let d:=originalNHNativeCovectorDerivative A
 let T:=originalNHNativeTwoTensorDerivative A
 let C:=fun l i j (z:E)=>actualNHScreenChristoffel A.a A.b A.c z l i j
 obtain ⟨reg,body⟩:=the_true_cholesky_rows_of_the_positive_original_horizon_screen_are_a_smooth_orthonormal_coframe_for_the_same_physical_metric A pos
 obtain ⟨rom,rot⟩:=the_full_covariant_derivatives_of_both_real_orthonormal_rows_are_rotations_by_the_one_actual_physical_angular_connection A op pos
 have freq(i:Fin 2):DifferentiableAt ℝ (f i) x:=((reg i).2.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have oreg(i:Fin 2):DifferentiableAt ℝ (om i) x:=((rom i).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have de(i j:Fin 2):d e i j x= -om i x*f j x:=(rot x hx i j).1
 have df(i j:Fin 2):D i (f j) x-(C 0 i j x*f 0 x+C 1 i j x*f 1 x)=om i x*e j x:=by
   simpa only [originalNHNativeCovectorDerivative,Fin.sum_univ_two] using (rot x hx i j).2
 have deD(i b j:Fin 2):D i (d e b j) x= -(D i (om b) x)*f j x-om b x*D i (f j) x:=by
   have germ:d e b j=ᶠ[𝓝 x](fun z=> -(om b z)*f j z):=by filter_upwards [op.mem_nhds hx] with z hz using (rot z hz b j).1
   have eq:=((oreg b).hasFDerivAt.neg.mul (freq j).hasFDerivAt).fderiv
   change fderiv ℝ (d e b j) x (eAxis (actualNHScreenIx i))=_
   rw [germ.fderiv_eq,show fderiv ℝ (fun z=> -(om b z)*f j z) x=_ from eq]
   simp only [originalNHNativeAngularDerivative,chartPartial,_root_.add_apply,_root_.smul_apply,_root_.neg_apply,Pi.neg_apply,smul_eq_mul];ring
 have dd(i b j:Fin 2):T (d e) i b j x=
   -(D i (om b) x-(C 0 i b x*om 0 x+C 1 i b x*om 1 x))*f j x-om b x*om i x*e j x:=by
   change D i (d e b j) x-∑l:Fin 2,(C l i b x*d e l j x+C l i j x*d e b l x)=_
   simp only [Fin.sum_univ_two,deD,de]
   linear_combination -(om b x)*(df i j)
 obtain ⟨K,ric,rv⟩:=the_whole_curvature_of_the_same_two_dimensional_charged_screen_is_paid_by_its_actual_scalar_curvature A op x hx
 have kk:K=0:=by
   have h:=ric 0 0
   change actualNHNativeScreenRicci A.a A.b A.c x 0 0=K*A.a x at h
   exact (mul_eq_zero.mp (h.symm.trans flat)).resolve_right (pos x hx).ne'
 have sq:=the_same_original_smooth_screen_connection_commutes_two_covariant_derivatives_of_any_actual_smooth_one_form_with_its_native_Riemann_curvature A op e (fun i=>(reg i).1) x hx 0 1 1
 change T (d e) 0 1 1 x - T (d e) 1 0 1 x = _ at sq
 simp only [dd,rv,kk,zero_mul,Finset.sum_const_zero,neg_zero] at sq
 have c0:C 0 0 1 x=C 0 1 0 x:=congrFun (the_actual_horizon_screen_connection_has_zero_torsion_on_its_own_two_original_direction_labels A 0 0 1) x
 have c1:C 1 0 1 x=C 1 1 0 x:=congrFun (the_actual_horizon_screen_connection_has_zero_torsion_on_its_own_two_original_direction_labels A 1 0 1) x
 rw [c0,c1] at sq
 apply mul_right_cancel₀ (body x hx).2.2.1.ne'
 linear_combination -sq
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_original_screen_has_closed_native_rotation_form_at_each_actual_flat_angular_point
