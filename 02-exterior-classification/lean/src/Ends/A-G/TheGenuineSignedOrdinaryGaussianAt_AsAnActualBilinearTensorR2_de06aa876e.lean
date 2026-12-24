import C30RSeatEndsTheOrdinaryNormalizedMaterialGaussianOfEveryActuallyCountedPositiveGravityEndPaysItsWholeSignedSharpFamilyWithAllRindlerOrdersInItsOriginalAngularRoomsR2
import C30RSeatEndsTheGenuineTwoNormalHorizonAxisGivesItsStaticRadialAndAngularBarrierCoefficientsAndActualCompactJetMarginsDirectlyFromItsSignedFourDimensionalFieldR2
import C30RSeatEndsBothKindsOfTheOriginalMixedRindlerEndPayTheUniformFirstDerivativeErrorOfTheirActualNonlinearADMSwitchAgainstTheParameterizedCapAtItsMovingPhysicalAngleBeforeAnyGlobalCoreBoundR6
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

local notation "PC" => 𝓘(ℝ,Ω)
local notation "Bil" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)

theorem the_genuine_ordinary_two_axis_signed_canonical_metric_at_its_own_physical_label_has_a_strict_positive_screen_and_a_single_positive_double_normal_coefficient_as_an_actual_bilinear_form
 [ChartedSpace Ω C][IsManifold PC ∞ C]
 (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
 (J:ℝ→ℝ×C→M)(κ T:ℝ)(i:C)(A:ActualNativeGaussianFermiWriter H J κ T i)
 (R:OriginalCountedSignedSharpOrdinaryRoom Q adm A)(s:ℝ)(ss:s∈Icc (0:ℝ) 1):
 let x:=c30rTod5LiftArmScreen ((chartAt Ω i) i)
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.G ((chartAt Ω i) i)
 let Y:=physicalSharpArmAxis (R.vel x)
 let h:=actualAngularCapCanonicalFactor s (γ Y Y) (R.electric x) (R.magnetic x) (R.twist x)
 let B:=h • c30rTod5NativeSharpEndScreen γ Y (actualAngularCapJitter s)
 0<h ∧ (∀a b:Ω,B a b=B b a) ∧ (∀a:Ω,a≠0→0<B a a) ∧
 ∀u v:E,chartB (R.g s) x u v=h/2*(u 0*v 1+u 1*v 0)+B (u 2,u 3) (v 2,v 3):=by
 intro x γ Y h B
 obtain ⟨gpos,_⟩:=c30rTod5_the_missing_vertex_of_the_actual_native_arm_has_a_strict_positive_screen_and_the_same_split_null_block H J κ T i A
 obtain ⟨_,_,_,_,_,_,sym⟩:=A.form
 have gs(a b:Ω):γ a b=γ b a:=by
   change chartB A.G x (c30rTod5LiftArmScreen a) (c30rTod5LiftArmScreen b)=chartB A.G x (c30rTod5LiftArmScreen b) (c30rTod5LiftArmScreen a)
   rw [chartB_eval,chartB_eval,Finset.sum_comm]
   congr 1
   funext q
   apply Finset.sum_congr rfl
   intro k _
   rw [sym x k q,mul_comm ((c30rTod5LiftArmScreen a) k) ((c30rTod5LiftArmScreen b) q)]
 have gp(a:Ω)(an:a≠0):0<γ a a:=gpos a an
 have good:=the_same_true_Ernst_trace_triple_and_positive_angular_metric_determine_the_whole_smooth_parameter_dependent_inner_cap_with_its_original_value_at_parameter_one
       (univ:Set ℝ) (fun _=>s) (fun _=>1) (fun _=>R.electric x) (fun _=>R.magnetic x) (fun _=>R.twist x)
       (fun _=>γ) (fun _=>Y) contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const (by intro z hz;exact ss) (by intro z hz;exact ⟨zero_lt_one,gs,gp⟩)
 obtain ⟨hp,_,bs,bp⟩:=good.2.2.1 0 (mem_univ _)
 refine ⟨hp,bs,bp,?_⟩
 let β:E→L[ℝ]Ω:=(axisRead 2).prod (axisRead 3)
 let K:E→L[ℝ]E→L[ℝ]ℝ:=(h/2) • ((axisRead 0).smulRight (axisRead 1)+(axisRead 1).smulRight (axisRead 0))+B.bilinearComp β β
 have form(u v:E):K u v=h/2*(u 0*v 1+u 1*v 0)+B (u 2,u 3) (v 2,v 3):=rfl
 have ax(k l:Ix4):chartB (R.g s) x (eAxis k) (eAxis l)=K (eAxis k) (eAxis l):=by
   rw [chartB_axes,form]
   have hh:=(R.exact_zero s ss).2.2.2 k l
   let q:=γ Y Y
   let ll:=actualAngularCapJitter s
   let co:=ll*(2+ll*q)/(1+ll*q)^2
   have screen(a b:Ω):B a b=h*(γ a b-co*(γ Y a*γ Y b)):=rfl
   rw [screen]
   change _ = h/2*((eAxis k) 0 * (eAxis l) 1 + (eAxis k) 1 * (eAxis l) 0) +
      h*(γ (physicalSharpArmAxis (eAxis k)) (physicalSharpArmAxis (eAxis l))-co*(γ Y (physicalSharpArmAxis (eAxis k))*γ Y (physicalSharpArmAxis (eAxis l))))
   change (R.g s x k l)=_ at hh
   simp only [sub_neg_eq_add,mul_neg] at hh
   rw [show -((2:ℝ)/3)=(-(2:ℝ))/3 by ring] at hh
   change (R.g s x k l)=h*(((eAxis k) 0 * (eAxis l) 1 + (eAxis k) 1 * (eAxis l) 0)/2+
      (γ (physicalSharpArmAxis (eAxis k)) (physicalSharpArmAxis (eAxis l))-co*γ Y (physicalSharpArmAxis (eAxis k))*γ Y (physicalSharpArmAxis (eAxis l)))) at hh
   rw [hh];ring
 intro u v
 rw [←form]
 conv_lhs=>rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
 conv_rhs=>rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
 simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,ax]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_ordinary_two_axis_signed_canonical_metric_at_its_own_physical_label_has_a_strict_positive_screen_and_a_single_positive_double_normal_coefficient_as_an_actual_bilinear_form
