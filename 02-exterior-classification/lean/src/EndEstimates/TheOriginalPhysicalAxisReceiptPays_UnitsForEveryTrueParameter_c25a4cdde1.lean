import C30RTod6UnequalPositiveUnits
import C30RSeatEndsTheActualTwoUnequalNormalUnitsAndTheSamePhysicalProjectiveScreenPayTheExactDeterminantAndTimeInverseOfTheStaticPositiveGravityBarrierMetricForAllParametersR2

namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Metric TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E"=>SpaceTimeModel
local notation "V"=>SpaceModel
local notation "Ω"=>(ℝ×ℝ)
local notation "u₁"=>(((1:ℝ),0):Ω)
local notation "u₂"=>(((0:ℝ),1):Ω)

private theorem sameTwoAngleLegs (B:Ω→L[ℝ]Ω→L[ℝ]ℝ)(x y:ℝ):
 B (x,y) (x,y)=B u₁ u₁*x*x+B u₁ u₂*x*y+B u₂ u₁*y*x+B u₂ u₂*y*y:=by
 have dec:(x,y)=x•u₁+y•u₂:=by ext <;> simp
 rw [dec]
 simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
 ring

/-- Every spatial direction, not just a chosen meridian, is positive in
the actual regular frame at the original angular mark. The two physical
rulers are independent; the sphere is the genuine spatial norm sphere. -/
theorem c30rTod6_the_same_physical_axis_receipt_pays_a_strict_positive_whole_spatial_three_plane_and_both_actual_signs_for_arbitrary_positive_normal_rulers
 (G:Cov2)(p:E)(p₀:p 0=0)(p₁:p 1=0)(μ ν:ℝ)(mp:0<μ)(np:0<ν)
 (γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(v:Ω)(l L:ℝ)(lp:0≤l)(sy:∀a b:Ω,γ a b=γ b a)(po:∀a:Ω,a≠0→0<γ a a)
 (receipt:c30rTod6PhysicalAxisReceipt (G p) γ v l L):
 let B:=c30rTod6TrueScaledRegularPull μ ν G p
 B.det<0 ∧ B 0 0<0 ∧ ∀w:V,w∈sphere 0 1→0<spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric B) w.ofLp:=by
 intro B
 let A:=L*μ*ν
 let S:=L • c30rTod5NativeSharpEndScreen γ v l
 have a0:0<A:=mul_pos (mul_pos receipt.1 mp) np
 have id:B=actualUnequalRindlerStaticFourGram L μ ν 1 1 S:=by
   rw [show B=c30rTod6TrueScaledRegularPull μ ν G p by rfl,
    c30rTod6_same_original_mark_supplies_the_unequal_regular_pressure_reader G p p₀ p₁ μ ν γ v l L receipt]
   ext i j
   fin_cases i <;> fin_cases j <;> simp [actualUnequalRindlerStaticFourGram,S]
 have vals:=the_static_true_two_normal_rindler_barrier_matrix_owns_its_uniformly_temporal_signature_and_its_exact_inverse_clock_for_its_own_unequal_normal_ratios
    γ v sy po l L μ ν 1 1 lp receipt.1 mp np zero_lt_one zero_lt_one
 have det:B.det<0:=id.symm ▸ vals.2.2.2.1
 have time:B 0 0<0:=by rw [id];change -(A*1^2*1^2)<0;simpa using a0
 refine ⟨det,time,?_⟩
 intro w hw
 have norm:‖w‖=1:=by simpa only [mem_sphere,dist_zero_right] using hw
 have wn:w≠0:=by intro h;rw [h,norm_zero] at norm;exact zero_ne_one norm
 let ξ:Ω:=(w 1,w 2)
 have project:=c30rTod5_the_original_positive_screen_pays_its_strict_projective_lower_bound_and_its_actual_symmetry γ sy po v l lp
 have pos(a:Ω)(ha:a≠0):0<S a a:=mul_pos receipt.1 (project.2.2.2 a ha)
 have form:spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric B) w.ofLp=A*(w 0)^2+S ξ ξ:=by
   rw [id]
   unfold ξ
   rw [sameTwoAngleLegs S (w 1) (w 2)]
   simp [spinPhysicalQuadratic,actualFillingAdaptedSpatialMetric,actualUnequalRindlerStaticFourGram,Fin.sum_univ_three,A]
   <;> ring
 rw [form]
 by_cases az:ξ=0
 · have w0:w 0≠0:=by
     intro h
     have h1:w 1=0:=congrArg Prod.fst az
     have h2:w 2=0:=congrArg Prod.snd az
     apply wn
     apply PiLp.ext
     intro i
     fin_cases i
     · exact h
     · exact h1
     · exact h2
   rw [az]
   simpa using mul_pos a0 (sq_pos_of_ne_zero w0)
 · exact add_pos_of_nonneg_of_pos (mul_nonneg a0.le (sq_nonneg _)) (pos ξ az)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_physical_axis_receipt_pays_a_strict_positive_whole_spatial_three_plane_and_both_actual_signs_for_arbitrary_positive_normal_rulers
