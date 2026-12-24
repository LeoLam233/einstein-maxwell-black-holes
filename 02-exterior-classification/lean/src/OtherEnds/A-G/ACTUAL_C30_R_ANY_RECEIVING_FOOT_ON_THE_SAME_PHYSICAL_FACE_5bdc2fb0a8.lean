import TOD6_OTHER_END_ACTUAL_C30R_THE_TWO_TRUE_SIGNED_CORNER_GENERATORS_KEEP_THEIR_PHYSICAL_ORIENTATION_AND_GIVE_THE_UNIQUE_NORMALIZED_MARK_OF_EVERY_ORDINARY_SHEET_ARC_THE_SAME_RAY_MEETS_R2

import TOD6_OTHER_END_ACTUAL_EVERY_POINT_OF_THE_TRUE_COMMON_ANGULAR_LIP_IS_AN_ACTUAL_DOUBLE_HORIZON_EVENT_IN_THE_CLOSURE_OF_THIS_SPECIFIC_SELECTED_OPEN_SIDE_AND_THE_NATIVE_ANGULAR_READER_IS_ITS_LEFT_INVERSE_R4

import TOD6_OTHER_END_ACTUAL_THE_NATIVE_CLOCK_COLUMN_OF_ANY_TRUE_ANGULAR_AND_TIME_PRODUCT_IN_A_SMOOTH_SPACETIME_FAMILY_EQUALS_THE_VELOCITY_OF_THE_VERY_SAME_FIXED_ANGLE_CURVE_WITH_NO_UNIT_RESCALING_R3

import TOD6_ACTUAL_TIME_REVERSE_HORIZON_AND_RAY_REGION

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput.ActualDoubleAxisMark

theorem in_any_receiving_foot_chart_of_the_true_selected_corner_the_reading_of_a_nondouble_cut_point_is_strictly_positive_and_its_actual_column_is_the_true_ordinary_mark_of_the_same_ray
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}
    {l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)}
    (A:H.ActualDoubleAxisMark l)(b:Bool)(F:A.room.ActualPhysicalFootChart b A.side):
    let D:=A.room;let X:=OriginalCornerTransversePlane D.axis;let E:=X×ℝ;let I:=𝓘(ℝ,E)
    let Q:=if b then H else H.horizonTimeReverse
    let v:=fun q:M=>mfderiv I STModel F.flow (F.read q) ((0:X),1)
    ∀ᶠ q in 𝓝 l.point,q∈closure A.side→q∈(if b then H.HplusClosed else H.HminusClosed)→q∉H.HplusClosed∩H.HminusClosed→
      0<(F.read q).2 ∧ F.flow (F.read q)=q ∧
       ∀o:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside),∀a:H.ActualDoubleAxisMark o,
        H.originalSameOrientedAffineGenerator (a.phase b) (q,v q)→
        Q.trueOrientedOrdinaryHorizonVelocity q (v q) ∧
          ∀k:TVec q,Q.trueOrientedOrdinaryHorizonVelocity q k→
          ∃t:ℝ,0<t ∧ v q=t • k ∧
            ∀u:TVec q,H.g q k u≠0→horizonObserverNormalize (H.g q) (v q) u=horizonObserverNormalize (H.g q) k u:=by
  intro D X E I Q v
  let J:=D.actualAngularLipImmersion
  let F₀:=chronoFuture H.g H.timeDirection H.saturatedEnd
  let P₀:=chronoPast H.g H.timeDirection H.saturatedEnd
  have face:Q.HplusClosed=(if b then H.HplusClosed else H.HminusClosed):=by cases b <;> first | rfl | exact H.horizonTimeReverse_future_horizon
  have sidein:A.side⊆H.outside:=A.inside
  have rt:Tendsto F.read (𝓝 l.point) (𝓝 (0:E)):=F.read_zero ▸ F.read_smooth.self_of_nhds.continuousAt.tendsto
  have yt:Tendsto (fun q:M=>(F.read q).1) (𝓝 l.point) (𝓝 (0:X)):=continuous_fst.continuousAt.tendsto.comp rt
  have lip:=D.each_point_of_its_real_common_lip_belongs_to_the_closure_of_the_same_selected_side_and_to_both_original_horizons_and_its_native_angle_reads_back_exactly A.side A.sideRead
  filter_upwards [F.flow_read,rt.eventually F.flow_smooth,rt.eventually (eventually_eventually_nhds.mpr F.side_face),yt.eventually F.lip,yt.eventually lip] with q read md side on0 onJ
  intro cl onFace no
  obtain ⟨atq,t0⟩:=read cl onFace
  let y: X:=(F.read q).1;let t:ℝ:=(F.read q).2;let c:=fun u:ℝ=>F.flow (y,u)
  have event:c t=q:=atq
  have positive:0<t:=by
    refine lt_of_le_of_ne t0 ?_
    intro zer
    have param:F.read q=(y,0):=Prod.ext rfl zer.symm
    have eq:q=J y:=atq.symm.trans ((congrArg F.flow param).trans on0)
    exact no (eq.symm ▸ (show J y∈H.HplusClosed∩H.HminusClosed from ⟨onJ.2.1,onJ.2.2.1⟩))
  have cd:MDifferentiableAt RModel STModel c t:=by
    have ins:ContMDiffAt RModel I ∞ (fun u:ℝ=>(y,u)) t:=contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.prodMk contDiffAt_id)
    exact (md.comp t ins).mdifferentiableAt (by simp)
  have vel:velocity c t=v q:=the_native_last_clock_column_of_a_joint_physical_sheet_chart_is_its_own_unrescaled_intrinsic_fixed_angle_spacetime_velocity F.flow y t (md.mdifferentiableAt (by simp))
  have toward:Tendsto (fun u:ℝ=>(y,u)) (𝓝 t) (𝓝 (F.read q)):=(continuous_const.prodMk continuous_id).tendsto t
  have stay:∀ᶠ u in 𝓝 t,c u∈Q.HplusClosed:=by
    filter_upwards [toward.eventually side,Ioi_mem_nhds positive] with u h pos
    rw [face];exact (h pos).2
  have cx:q∈closure H.outside:=closure_mono sidein cl
  have cf:q∈closure F₀:=closure_mono (show H.outside⊆F₀ from fun _ h=>h.2) cx
  have cp:q∈closure P₀:=closure_mono (show H.outside⊆P₀ from fun _ h=>h.1) cx
  have ordinary:q∈Q.Hplus:=by
    cases bb:b
    · have lower:q∈H.HminusClosed:=by simpa only [bb,Bool.false_eq_true,ite_false] using onFace
      have notupper:q∉H.HplusClosed:=fun u=>no ⟨u,lower⟩
      have inside:q∈interior P₀:=by by_contra h;exact notupper ⟨cp,h⟩
      have eq:Q=H.horizonTimeReverse:=by simp only [Q,bb,Bool.false_eq_true,ite_false]
      rw [eq]
      exact ⟨H.horizonTimeReverse_future_horizon.symm ▸ lower,H.horizonTimeReverse_chronoFuture.symm ▸ (show q∈P₀ from interior_subset inside)⟩
    · have upper:q∈H.HplusClosed:=by simpa only [bb,ite_true] using onFace
      have notlower:q∉H.HminusClosed:=fun l=>no ⟨upper,l⟩
      have inside:q∈interior F₀:=by by_contra h;exact notlower ⟨cf,h⟩
      have eq:Q=H:=by simp only [Q,bb,ite_true]
      rw [eq];exact ⟨upper,interior_subset inside⟩
  refine ⟨positive,atq,?_⟩
  intro o a hit
  have phase:(c t,velocity c t)=(q,v q):=Prod.ext event vel
  have h:=a.a_true_ordinary_sheet_arc_on_the_signed_corner_ray_reads_the_same_oriented_ordinary_generator_and_has_the_same_physical_normalization_for_every_transverse_observer b c t (phase.symm ▸ hit) (event.symm ▸ ordinary) cd stay
  change Q.trueOrientedOrdinaryHorizonVelocity (c t) (velocity c t) ∧ _ at h
  rw [event,vel] at h
  exact ⟨h.1,fun k hk=>by obtain ⟨⟨d,dp,eq⟩,norm,_⟩:=h.2 k hk;exact ⟨d,dp,eq,norm⟩⟩

end ClassificationInput.ActualDoubleAxisMark
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualDoubleAxisMark.in_any_receiving_foot_chart_of_the_true_selected_corner_the_reading_of_a_nondouble_cut_point_is_strictly_positive_and_its_actual_column_is_the_true_ordinary_mark_of_the_same_ray
