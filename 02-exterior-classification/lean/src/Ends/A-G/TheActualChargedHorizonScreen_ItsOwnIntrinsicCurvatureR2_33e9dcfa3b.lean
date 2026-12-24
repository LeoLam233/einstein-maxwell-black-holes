import integration_tod3.RestActualMaxwellSpatialPDE
import TOD4_DEGENERATE_END_ACTUAL_NH_SAME_ELECTROVAC_SCREEN_EQUATIONS_R4
import TOD4_DEGENERATE_END_ACTUAL_NH_DENSITY_SHEAR_IDENTITIES_R2
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive EMClassification.Tod4 EMClassification.WedgeEdge EMClassification.Tod3.StationaryRicci
noncomputable section
set_option maxHeartbeats 0

/-- All covariant slots here are the two angular directions of the fixed
charged solution; no basis of curvature eigenvectors is selected. -/
def originalNHNativeAngularDerivative (i:Fin 2)(f:SpaceTimeModel→ℝ)(z:SpaceTimeModel):ℝ:=
 chartPartial f z (actualNHScreenIx i)
def originalNHNativeCovectorDerivative {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)
 (w:Fin 2→SpaceTimeModel→ℝ)(i j:Fin 2)(z:SpaceTimeModel):ℝ:=
 originalNHNativeAngularDerivative i (w j) z-
 ∑l:Fin 2,actualNHScreenChristoffel A.a A.b A.c z l i j*w l z
def originalNHNativeTwoTensorDerivative {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)
 (H:Fin 2→Fin 2→SpaceTimeModel→ℝ)(i j k:Fin 2)(z:SpaceTimeModel):ℝ:=
 originalNHNativeAngularDerivative i (H j k) z-
 ∑l:Fin 2,(actualNHScreenChristoffel A.a A.b A.c z l i j*H l k z+
 actualNHScreenChristoffel A.a A.b A.c z l i k*H j l z)
def originalNHNativeCommutatorCurvature {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)
 (a b i j:Fin 2)(z:SpaceTimeModel):ℝ:=
 let C:=fun k l m (v:SpaceTimeModel)=>actualNHScreenChristoffel A.a A.b A.c v k l m
 originalNHNativeAngularDerivative i (C a j b) z-originalNHNativeAngularDerivative j (C a i b) z+
 ∑l:Fin 2,(C a i l z*C l j b z-C a j l z*C l i b z)

theorem the_actual_horizon_screen_connection_has_zero_torsion_on_its_own_two_original_direction_labels
 {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(k i j:Fin 2):
 (fun z=>actualNHScreenChristoffel A.a A.b A.c z k i j)=
 (fun z=>actualNHScreenChristoffel A.a A.b A.c z k j i):=by
 let g:=fun (i j:Fin 2)(z:SpaceTimeModel)=>actualNHScreenCov A.a A.b A.c z i j
 have sym (i j:Fin 2):g i j=g j i:=by fin_cases i <;> fin_cases j <;> rfl
 funext z;unfold actualNHScreenChristoffel;congr 1
 apply Finset.sum_congr rfl
 intro m _;congr 1
 change originalNHNativeAngularDerivative i (g m j) z+originalNHNativeAngularDerivative j (g m i) z-originalNHNativeAngularDerivative m (g i j) z=
   originalNHNativeAngularDerivative j (g m i) z+originalNHNativeAngularDerivative i (g m j) z-originalNHNativeAngularDerivative m (g j i) z
 rw [sym i j];ring

theorem the_same_original_smooth_screen_connection_commutes_two_covariant_derivatives_of_any_actual_smooth_one_form_with_its_native_Riemann_curvature
 {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(op:IsOpen U)(w:Fin 2→SpaceTimeModel→ℝ)
 (ws:∀i,ContDiffOn ℝ ∞ (w i) U)(x:SpaceTimeModel)(hx:x∈U)(i j b:Fin 2):
 let E:=originalNHNativeCovectorDerivative A w
 originalNHNativeTwoTensorDerivative A E i j b x-originalNHNativeTwoTensorDerivative A E j i b x=
  -(∑a:Fin 2,originalNHNativeCommutatorCurvature A a b i j x*w a x):=by
 intro E
 let D:=originalNHNativeAngularDerivative
 let C:=fun k l m (v:SpaceTimeModel)=>actualNHScreenChristoffel A.a A.b A.c v k l m
 have wc(k:Fin 2):DifferentiableAt ℝ (w k) x:=((ws k).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have cc(a b c:Fin 2):DifferentiableAt ℝ (C a b c) x:=((A.screen_connection_smooth op a b c).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have dc(j k:Fin 2):DifferentiableAt ℝ (D j (w k)) x:=
   ((actual_chartPartial_smoothCoefficients _ U op (ws k) (actualNHScreenIx j)).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have sym(a l k:Fin 2):C a l k=C a k l:=the_actual_horizon_screen_connection_has_zero_torsion_on_its_own_two_original_direction_labels A a l k
 have rot:D i (D j (w b)) x=D j (D i (w b)) x:=
   EMClassification.Tod3.RestHarmonic.rest_scalar_second_derivatives_commute _ x (((ws b).contDiffAt (op.mem_nhds hx)).of_le (by simp)) _ _
 have deriv(a l k:Fin 2):D a (E l k) x=
    D a (D l (w k)) x-∑m:Fin 2,(D a (C m l k) x*w m x+C m l k x*D a (w m) x):=by
   have ep:E l k=(fun z=>D l (w k) z-(C 0 l k z*w 0 z+C 1 l k z*w 1 z)):=by
     funext z;simp [E,originalNHNativeCovectorDerivative,C,D,Fin.sum_univ_two]
   have eq:=((dc l k).hasFDerivAt.sub
      (((cc 0 l k).hasFDerivAt.mul (wc 0).hasFDerivAt).add ((cc 1 l k).hasFDerivAt.mul (wc 1).hasFDerivAt))).fderiv
   change fderiv ℝ (E l k) x (eAxis (actualNHScreenIx a))=_
   rw [ep,show fderiv ℝ (fun z=>D l (w k) z-(C 0 l k z*w 0 z+C 1 l k z*w 1 z)) x=_ from eq]
   simp only [_root_.sub_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul,Fin.sum_univ_two,D,originalNHNativeAngularDerivative,chartPartial]
   ring
 have t0:=congrFun (sym 0 i j) x
 have t1:=congrFun (sym 1 i j) x
 change D i (E j b) x-(∑m:Fin 2,(C m i j x*E m b x+C m i b x*E j m x))-
   (D j (E i b) x-(∑m:Fin 2,(C m j i x*E m b x+C m j b x*E i m x)))=_
 rw [deriv,deriv,rot]
 dsimp only [C] at t0 t1
 simp only [E,originalNHNativeCovectorDerivative,originalNHNativeCommutatorCurvature,Fin.sum_univ_two,D,C,t0,t1]
 ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_original_smooth_screen_connection_commutes_two_covariant_derivatives_of_any_actual_smooth_one_form_with_its_native_Riemann_curvature
