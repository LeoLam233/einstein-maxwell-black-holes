import TOD6_OTHER_END_ACTUAL_C30R_TWO_ACTUAL_REGISTERED_MOVING_CORNER_MARKS_OWN_THE_NORMALIZED_POSITIVE_HALF_PAIR_AND_RECIPROCAL_TRUE_STATIONARY_TRANSPORT_FOR_ANY_POSITIVE_OUTGOING_GAUGES_R3
import TOD6_OTHER_END_ACTUAL_C30R_THE_STATIONARY_ACTION_OF_THE_ORIGINAL_LORENTZ_METRIC_IS_A_TRUE_GROUP_ON_ORIGINAL_TANGENT_PHASES_AND_COMMUTES_WITH_POSITIVE_VELOCITY_SCALING
import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_KILLING_GROUP_ACTS_JOINTLY_CONTINUOUSLY_FOR_ALL_TIME_ON_THE_WHOLE_TRUE_SEPARATED_BIFURCATION_SURFACE_WITH_ITS_OWN_POINT_PROJECTION_AND_BOTH_CLOSED_HORIZON_LABELS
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

namespace ClassificationInput
variable [MeasurableSpace M][BorelSpace M]

/-- On actual corners the boost is measured on the original metric, not chosen
independently of the source/target rays. No common angular return is needed. -/
theorem every_actual_separated_double_label_carries_the_same_original_positive_normal_boost_cocycle_measured_from_its_genuinely_translated_frames_and_the_exact_gauge_coboundary_at_all_real_times
    (H:ClassificationInput (M:=M) (S:=S))(A:(y:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark y.val)
    (f:H.originalPhysicalSeparatedDoubleSurface→ℝ)(fp:∀y,0<f y):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let P:=H.originalDoubleKillingLabel
    let q:=fun y:X=>y.val.point;let k:=fun y:X=>(A y).gaugedOutgoing (f y);let n:=fun y:X=>(A y).gaugedIncoming (f y)
    let a:=fun (s:ℝ)(y:X)=>2*H.g (q (P s y)) (H.framePush s (q y) (k y)) (n (P s y))
    (∀s y,0<a s y ∧ H.framePush s (q y) (k y)=a s y • k (P s y) ∧
      H.framePush s (q y) (n y)=(a s y)⁻¹ • n (P s y)) ∧
       (∀y,a 0 y=1) ∧ (∀t s y,a (t+s) y=a s y*a t (P s y)) ∧
       ∀(w:X→ℝ)(s:ℝ)(y:X),
        2*H.g (q (P s y)) (H.framePush s (q y) (Real.exp (w y) • k y)) (Real.exp (-w (P s y)) • n (P s y))=
          Real.exp (w y-w (P s y))*a s y:=by
  intro X P q k n a
  obtain ⟨_,pzero,padd,point⟩:=H.the_actual_Killing_action_on_the_original_separated_bifurcation_surface_itself_is_jointly_continuous_has_the_exact_group_law_and_projects_to_the_same_original_spacetime_flow
  obtain ⟨compose,scale,_⟩:=H.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity
  let z:=fun y:X=>(q y,k y)
  have original(y:X):H.g (q y) (k y) (n y)=1/2:=((A y).each_arbitrarily_gauged_true_outgoing_axis_has_its_own_positive_pair_and_half_normalized_reciprocal_incoming_axis _ (fp y)).2
  have unique(s:ℝ)(y:X)(m:ℝ)(v:H.framePush s (q y) (k y)=m • k (P s y)):a s y=m:=by
    let G:ChartBilinear:=H.g (q (P s y))
    let K:=k (P s y);let N:=n (P s y)
    have e:G (m • K) N=m*(G K N):=congrArg (fun L:SpaceTimeModel→L[ℝ]ℝ=>L N) (G.map_smul m K)
    have pair:G K N=1/2:=original _
    change 2*G (H.framePush s (q y) (k y)) N=m
    rw [v,show G (m • k (P s y)) N=m*(G K N) from e,pair];ring
  have first(s:ℝ)(y:X):0<a s y ∧ H.framePush s (q y) (k y)=a s y • k (P s y) ∧ H.framePush s (q y) (n y)=(a s y)⁻¹ • n (P s y):=by
    obtain ⟨_,_,m,mp,hi,lo⟩:=(A y).the_two_independently_gauged_actual_axes_at_the_genuine_translated_separated_label_have_positive_reciprocal_normal_transport_for_the_original_Killing_map s (A (P s y)) (f y) (f (P s y)) (fp _) (fp _)
    have eq:=unique s y m hi
    rw [eq];exact ⟨mp,hi,lo⟩
  have full(s:ℝ)(y:X):H.stationaryPhase s (z y)=phaseScale (a s y) (z (P s y)):=Prod.ext (point s y).symm (first s y).2.1
  refine ⟨first,?_,?_,?_⟩
  · intro y
    apply unique
    rw [show P 0 y=y from pzero y,H.framePush_zero,one_smul]
  · intro t s y
    have combined:H.stationaryPhase (t+s) (z y)=phaseScale (a s y*a t (P s y)) (z (P (t+s) y)):=calc
      _=H.stationaryPhase t (H.stationaryPhase s (z y)):=(compose s t _).symm
      _=phaseScale (a s y) (H.stationaryPhase t (z (P s y))):=by rw [full,scale]
      _=phaseScale (a s y) (phaseScale (a t (P s y)) (z (P t (P s y)))):=by rw [full]
      _=phaseScale (a s y*a t (P s y)) (z (P (t+s) y)):=by
        rw [show P (t+s) y=P t (P s y) from padd s t y];apply Prod.ext
        · rfl
        · exact smul_smul _ _ _
    exact unique _ _ _ (congrArg Prod.snd combined)
  · intro w s y
    let G:ChartBilinear:=H.g (q (P s y))
    let M₁:SpaceTimeModel→L[ℝ]SpaceTimeModel:=H.framePush s (q y)
    let v:=M₁ (k y);let l:=n (P s y)
    let c:=Real.exp (w y);let d:=Real.exp (-w (P s y))
    have left:G (c • v) (d • l)=c*(G v (d • l)):=congrArg (fun L:SpaceTimeModel→L[ℝ]ℝ=>L (d • l)) (G.map_smul c v)
    have right:G v (d • l)=d*(G v l):=(G v).map_smul _ _
    have price:Real.exp (w y-w (P s y))=c*d:=by rw [sub_eq_add_neg,Real.exp_add]
    change 2*G (M₁ (c • k y)) (d • l)=Real.exp (w y-w (P s y))*(2*G v l)
    rw [M₁.map_smul c (k y),left,right,price];ring
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.every_actual_separated_double_label_carries_the_same_original_positive_normal_boost_cocycle_measured_from_its_genuinely_translated_frames_and_the_exact_gauge_coboundary_at_all_real_times
