import C30RSeatEndsFiniteRindlerCover
import TOD6_OTHER_END_ACTUAL_C30R_THE_GENUINE_ORIGINAL_SEPARATED_DOUBLE_LOCUS_HAS_A_PHYSICALLY_MEASURED_POSITIVE_NORMAL_BOOST_COCYCLE_AT_EVERY_REAL_TIME_AND_THE_EXACT_POINTWISE_EXPONENTIAL_CHANGE_UNDER_ANY_ANGULAR_GAUGE_R4
import TOD6_OTHER_END_ACTUAL_C30R_ANY_REAL_STATIONARY_TIME_BETWEEN_TWO_MOVING_ACTUAL_CORNER_LABELS_TRANSPORTS_THEIR_ENTIRE_TRUE_NORMAL_EXPONENTIAL_WEDGES_AND_PAYS_THE_RECIPROCAL_BOOST_IN_INDEPENDENT_RECEIVING_FRAMES
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.ClassificationInput Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

def normalLogTime (x z:ℝ):ℝ:=(Real.log x-Real.log z)/2
def normalLogRadius (x z:ℝ):ℝ:=-(Real.log x+Real.log z)/2

/-- In the physical normal coordinates (not in a chart translated by fiat)
the stationary time changes by the *measured* log boost. This remains true
for arbitrary attained normal launches, not just an infinitesimal or a
chosen angular return. The logarithmic radius is unchanged. -/
theorem the_original_doubled_normal_planes_have_an_all_time_stationary_exponential_action_with_its_exact_physical_log_boost_and_invariant_radius
    (H:ClassificationInput (M:=M) (S:=S)):
    let X:=H.originalPhysicalSeparatedDoubleSurface
    ∃A:(y:X)→H.ActualDoubleAxisMark y.val,∀f:X→ℝ,(∀y,0<f y)→
    let P:=H.originalDoubleKillingLabel;let q:=fun y:X=>y.val.point
    let k:=fun y:X=>(A y).gaugedOutgoing (f y);let n:=fun y:X=>(A y).gaugedIncoming (f y)
    let phase:=originalCornerNormalPhase q k n
    let a:=fun (s:ℝ)(y:X)=>2*H.g (q (P s y)) (H.framePush s (q y) (k y)) (n (P s y))
    (∀y,∃O:Set (ℝ×ℝ),IsOpen O ∧ (0:ℝ×ℝ)∈O ∧
      ∀v∈O,∃w,H.Flight 1 (phase y v.1 v.2) w) ∧
    (∀s y,0<a s y ∧ H.framePush s (q y) (k y)=a s y • k (P s y) ∧
      H.framePush s (q y) (n y)=(a s y)⁻¹ • n (P s y)) ∧
    (∀y,a 0 y=1) ∧ (∀t s y,a (t+s) y=a s y*a t (P s y)) ∧
    (∀s y x z,H.stationaryPhase s (phase y x z)=phase (P s y) (a s y*x) ((a s y)⁻¹*z)) ∧
    (∀s y x z w,H.Flight 1 (phase y x z) w→
      H.Flight 1 (phase (P s y) (a s y*x) ((a s y)⁻¹*z)) (H.stationaryPhase s w) ∧
      H.actualExpBase (phase (P s y) (a s y*x) ((a s y)⁻¹*z))=H.flow.eval s (H.actualExpBase (phase y x z))) ∧
    (∀s y x z,x≠0→z≠0→
      normalLogTime (a s y*x) ((a s y)⁻¹*z)=normalLogTime x z+Real.log (a s y) ∧
      normalLogRadius (a s y*x) ((a s y)⁻¹*z)=normalLogRadius x z) ∧
    ∀(w:X→ℝ)(s:ℝ)(y:X),
      2*H.g (q (P s y)) (H.framePush s (q y) (Real.exp (w y) • k y)) (Real.exp (-w (P s y)) • n (P s y))=
       Real.exp (w y-w (P s y))*a s y :=by
  classical
  intro X
  have register(y:X):Nonempty (H.ActualDoubleAxisMark y.val):=by
    obtain ⟨A,_⟩:=H.the_registered_original_double_axis_mark_and_the_open_separated_side_window_can_always_be_chosen_to_use_the_identical_original_physical_room_and_DOC_representative y.val y.property.1 y.property.2
    exact ⟨A⟩
  let A:=fun y:X=>Classical.choice (register y)
  refine ⟨A,?_⟩
  intro f fp P q k n phase a
  obtain ⟨moving,zero,add,cob⟩:=H.every_actual_separated_double_label_carries_the_same_original_positive_normal_boost_cocycle_measured_from_its_genuinely_translated_frames_and_the_exact_gauge_coboundary_at_all_real_times A f fp
  have move(s:ℝ)(y:X)(x z:ℝ):H.stationaryPhase s (phase y x z)=phase (P s y) (a s y*x) ((a s y)⁻¹*z):=by
    apply Prod.ext
    · rfl
    · let D:=H.framePush s (q y)
      change D (x • k y+z • n y)=(a s y*x) • k (P s y)+((a s y)⁻¹*z) • n (P s y)
      rw [map_add,map_smul,map_smul,show D (k y)=a s y • k (P s y) from (moving s y).2.1,
        show D (n y)=(a s y)⁻¹ • n (P s y) from (moving s y).2.2,smul_smul,smul_smul,mul_comm x,mul_comm z]
  refine ⟨?_,moving,zero,add,move,?_,?_,cob⟩
  · intro y
    let L:=fun _:Unit=>y
    let K:=fun _:Unit=>k y
    let N:=fun _:Unit=>n y
    obtain ⟨U,uo,u0,pay⟩:=H.any_true_stationary_translation_of_an_actual_separated_corner_carries_the_whole_original_two_normal_exponential_patch_to_the_independently_chosen_receiving_corner_even_when_the_label_and_scale_change L K N () continuousAt_const L K N continuousAt_const continuousAt_const
    let pick:=fun v:ℝ×ℝ=>(v,())
    refine ⟨pick ⁻¹' U,uo.preimage (continuous_id.prodMk continuous_const),u0,?_⟩
    intro v hv
    exact (pay (pick v) hv).1
  · intro s y x z w fly
    have trans:=H.stationaryPhase_flight s fly
    change H.Flight 1 (H.stationaryPhase s (phase y x z)) (H.stationaryPhase s w) at trans
    rw [move] at trans
    refine ⟨trans,?_⟩
    unfold ClassificationInput.actualExpBase
    rw [H.actualExpPhase_eq_of_true_flight fly,H.actualExpPhase_eq_of_true_flight trans]
    rfl
  · intro s y x z hx hz
    have h:(a s y)≠0:=(moving s y).1.ne'
    simp only [normalLogTime,normalLogRadius,Real.log_mul h hx,Real.log_mul (inv_ne_zero h) hz,Real.log_inv]
    constructor <;> ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_doubled_normal_planes_have_an_all_time_stationary_exponential_action_with_its_exact_physical_log_boost_and_invariant_radius
