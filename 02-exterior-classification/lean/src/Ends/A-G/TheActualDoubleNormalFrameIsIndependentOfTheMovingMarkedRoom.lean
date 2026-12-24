import C30RSeatEndsMarkedBoost
import TOD6_OTHER_END_ACTUAL_C30R_EACH_ACTUAL_SIGNED_FOOT_CHART_REGISTERS_THE_GENUINE_SEPARATED_BIFURCATION_ORIGIN_OF_EVERY_ATTAINED_OUTGOING_CLOCK_SAMPLE_AT_EVERY_NEARBY_ANGLE_IN_A_COMMON_DISK
import TOD6_OTHER_END_ACTUAL_AT_ONE_SELECTED_ORIGINAL_SEPARATED_LABEL_ANY_TWO_REAL_OPEN_SIDE_REPRESENTATIVES_HAVE_IDENTICAL_CLOSURES_ON_A_SINGLE_UNRESTRICTED_SPACETIME_NEIGHBORHOOD_R2
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem observer_fixes_a_true_positive_ray (G:ChartBilinear)(W k K:SpaceTimeModel)(c:ℝ)(cn:c≠0)(eq:K=c • k):
    (-(G W K))⁻¹ • K=(-(G W k))⁻¹ • k:=by
  rw [eq,(G W).map_smul,smul_eq_mul,←mul_neg,mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ cn,mul_one]

private theorem fixed_pair_fixes_the_second_true_axis (G:ChartBilinear)(v n N:SpaceTimeModel)(c:ℝ)(cn:c≠0)(eq:N=c • n):
    (2*G v N)⁻¹ • N=(2*G v n)⁻¹ • n:=by
  have s:2*G v N=c*(2*G v n):=by rw [eq,(G v).map_smul,smul_eq_mul];ring
  rw [s,eq,mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ cn,mul_one]

/-- At EVERY nearby angle of the same genuine corner room, the two actual
off-centre physical columns compare positively with every independently
chosen registration of that same separated origin. Normalizing the outgoing
column by a common observer and the incoming one by the physical half-pair
therefore erases the arbitrary registration pointwise on a full open room. -/
theorem near_every_actual_separated_bifurcation_origin_the_two_true_smooth_off_center_columns_after_observer_normalization_are_exactly_the_arbitrary_moving_registration_of_the_same_separated_label
    {H:ClassificationInput (M:=M) (S:=S)}{l:ActualS1OriginalLabel H}(A:H.ActualDoubleAxisMark l):
    let Y:=OriginalCornerTransversePlane A.room.axis;let I:=𝓘(ℝ,Y×ℝ)
    let Q:=A.room.actualAngularLipImmersion;let col:=fun (i:Bool)(y:Y)=>mfderiv I STModel (A.foot i).flow (y,0) ((0,1):Y×ℝ)
    ∀ᶠ y:Y in 𝓝 0,∀m:ActualS1OriginalLabel H,m.point=Q y→m.germ=𝓝[A.side] (Q y)→∀B:H.ActualDoubleAxisMark m,
      (∀i,∃c:ℝ,0<c ∧ col i y=c • (B.phase i).2) ∧
      ∀W:TVec m.point,let G:=H.g m.point;let h:=(-G W (B.phase true).2)⁻¹
        let V:=(-G W (col true y))⁻¹ • col true y
        V=B.gaugedOutgoing h ∧ (2*G V (col false y))⁻¹ • col false y=B.gaugedIncoming h:=by
  classical
  intro Y I Q col
  let good:=fun (i:Bool)(y:Y)=>
    let F:=A.foot i;let f:=fun t:ℝ=>F.flow (y,t)
    f 0=Q y ∧ velocity f 0=col i y ∧ velocity f 0≠0 ∧
       ∀ᶠ t:ℝ in 𝓝 0,ContMDiffAt RModel STModel ∞ f t ∧ (0<t→
          f t∈closure A.side∩(if i then H.HplusClosed else H.HminusClosed) ∧ H.g (f t) (velocity f t) (velocity f t)=0)
  have g(i:Bool):∀ᶠ y:Y in 𝓝 0,good i y:=(A.foot i).every_true_off_center_angular_origin_of_a_registered_corner_has_an_immersed_outgoing_arc_in_the_same_selected_original_closed_face_with_null_physical_velocity
  filter_upwards [g true,g false] with y hi lo
  intro m pm gm B
  have all(i:Bool):∃c:ℝ,0<c ∧ col i y=c • (B.phase i).2:=by
    let f:=fun t:ℝ=>(A.foot i).flow (y,t)
    have gi:good i y:=by cases i <;> assumption
    obtain ⟨f0,vel,nz,data⟩:=gi
    have base:f 0=m.point:=f0.trans pm.symm
    have reg:m.germ=𝓝[A.side] m.point:=by rw [pm];exact gm
    have closed:=(two_representatives_of_one_true_separated_original_exterior_label_agree_as_open_sides_and_as_closed_sides_near_its_physical_base_point m A.side B.side reg B.germ).2
    have toM:Tendsto f (𝓝 0) (𝓝 m.point):=by
      have a:ContinuousAt f 0:=data.self_of_nhds.1.continuousAt
      exact base ▸ a.tendsto
    have hits:∀ᶠ t:ℝ in 𝓝 0,0<t→f t∈closure B.side∩(if i then H.HplusClosed else H.HminusClosed) ∧ H.g (f t) (velocity f t) (velocity f t)=0:=by
      filter_upwards [data,toM.eventually closed] with t v c
      exact fun pos=>⟨⟨c.mp (v.2 pos).1.1,(v.2 pos).1.2⟩,(v.2 pos).2⟩
    obtain ⟨_,_,pos,mult⟩:=(B.foot i).any_smooth_immersed_outgoing_null_arc_in_the_selected_closed_horizon_has_the_actual_angular_origin_and_is_a_positive_multiple_of_the_registered_native_clock_at_the_lip f base (data.mono (fun _ w=>w.1)) nz hits
    exact ⟨_,pos,vel.symm.trans mult⟩
  refine ⟨all,?_⟩
  intro W G h V
  obtain ⟨c,cp,ce⟩:=all true
  obtain ⟨b,bp,be⟩:=all false
  have v:V=B.gaugedOutgoing h:=observer_fixes_a_true_positive_ray G W _ _ c cp.ne' ce
  refine ⟨v,?_⟩
  rw [v]
  exact fixed_pair_fixes_the_second_true_axis G _ _ _ b bp.ne' be
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.near_every_actual_separated_bifurcation_origin_the_two_true_smooth_off_center_columns_after_observer_normalization_are_exactly_the_arbitrary_moving_registration_of_the_same_separated_label
