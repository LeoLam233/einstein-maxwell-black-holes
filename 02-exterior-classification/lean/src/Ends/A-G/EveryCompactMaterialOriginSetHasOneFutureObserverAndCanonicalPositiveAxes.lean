import C30RSeatEndsTheActualDoubleNormalFrameIsIndependentOfTheMovingMarkedRoom
import TOD4_TOD5_S1_ACTUAL_ORIGINAL_COMPACT_PHYSICAL_FOOTPRINT_PRODUCES_ONE_SMOOTH_FUTURE_OBSERVER_ON_ONE_OPEN_NEIGHBORHOOD
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

theorem original_observer_pairs_strictly_negatively_with_the_actual_marked_outgoing_axis
    {H:ClassificationInput (M:=M) (S:=S)}{l:ActualS1OriginalLabel H}(A:H.ActualDoubleAxisMark l)(W:TVec l.point)
    (seen:FutureTimelike H.g H.timeDirection l.point W):H.g l.point W (A.phase true).2<0:=by
  let p:=l.point;let k:=(A.phase true).2
  have data:=A.room.the_two_selected_native_outgoing_corner_axes_are_physically_future_and_past_null_for_the_actual_original_time_direction_and_have_strictly_positive_cross_pairing A.orientation
  have ori:FutureCausal H.g H.timeDirection p k:=by
    change FutureCausal H.g H.timeDirection l.point (A.foot true).trueOutgoingClockColumn
    rw [A.column true]
    simpa only [ite_true] using data.2.2.1
  let G:ChartBilinear:=H.g p
  let time:SpaceTimeModel:=H.timeDirection p
  let v:SpaceTimeModel:=W
  have negrow (v:SpaceTimeModel):G (-k) v= -(G k v):=congrArg (fun g:SpaceTimeModel→L[ℝ]ℝ=>g v) (G.map_neg k)
  have kn:k≠0:=by
    intro z
    have test:G k time<0:=ori.2
    rw [z,G.map_zero] at test
    change (0:ℝ)<0 at test
    exact (lt_irrefl (0:ℝ)) test
  have ne:H.g p k W≠0:=fun h=>(not_le_of_gt seen.1) (actualLorentz_causalPerp_nonnegative H.g H.lorentz p k W kn ori.1 h)
  have neg:H.g p k W<0:=by
    rcases lt_or_gt_of_ne ne with h|h
    · exact h
    · have n:G (-k) (-k)≤0:=by rw [negrow,(G k).map_neg,neg_neg];exact ori.1
      have wrong:G (-k) v<0:=(negrow v).symm ▸ neg_lt_zero.mpr h
      have last:=(H.the_true_future_causal_cone_test_for_a_nonzero_causal_vector_is_unchanged_when_the_given_future_timelike_observer_is_replaced_by_the_original_global_time_direction p (-k) W seen n wrong).2
      have lp:G (-k) time<0:=last
      have hpos:0<G k time:=neg_lt_zero.mp ((negrow time) ▸ lp)
      exact ((not_lt_of_ge ori.2.le) hpos).elim
  have sym:H.g p W k=H.g p k W:=by
    obtain ⟨B,eq⟩:=H.lorentz p;rw [eq W k,eq k W];simp only [mul_comm]
  exact sym.symm ▸ neg

/-- A compact family of ACTUAL separated origins can use independently
chosen marked rooms at all of its angles. A single genuine smooth
future spacetime observer fixes the same physical normalized pair on
the entire family, on an open neighbourhood of it, and in every local
two-foot angle chart. It also preserves the original stationary boost
system (valid for all real times, not just for returns). -/
theorem every_compact_set_of_the_original_separated_bifurcation_surface_has_one_positive_observer_gauge_on_its_actual_moving_axes_with_one_all_time_true_boost_system
    (H:ClassificationInput (M:=M) (S:=S))(K:Set H.originalPhysicalSeparatedDoubleSurface)(kc:IsCompact K)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point
    ∃(O:Set M)(W:(p:M)→TVec p)(h:X→ℝ),IsOpen O ∧ q '' K⊆O ∧
      (∀p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime W p) z) ∧
      (∀p∈O,FutureTimelike H.g H.timeDirection p (W p)) ∧
      (∀m,0<h m) ∧ (∀m,q m∈O→h m=(-H.g (q m) (W (q m)) ((B m).phase true).2)⁻¹) ∧
      (∀m,q m∈O→H.g (q m) (W (q m)) ((B m).gaugedOutgoing (h m))= -1) ∧
      TrueMeasuredBoostSystem H B ∧
      ∀(l:X)(A:H.ActualDoubleAxisMark l.val),q l∈O→
       let Y:=OriginalCornerTransversePlane A.room.axis;let I:=𝓘(ℝ,Y×ℝ)
       let J:=A.room.actualAngularLipImmersion;let col:=fun (i:Bool)(y:Y)=>mfderiv I STModel (A.foot i).flow (y,0) ((0,1):Y×ℝ)
       ∀ᶠ y:Y in 𝓝 0,∀m:X,q m=J y→m.val.germ=𝓝[A.side] (J y)→
         let G:=H.g (q m);let v:=(-G (W (q m)) (col true y))⁻¹ • col true y
         v=(B m).gaugedOutgoing (h m) ∧ (2*G v (col false y))⁻¹ • col false y=(B m).gaugedIncoming (h m):=by
  classical
  intro X q
  have qc:Continuous q:=OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val
  obtain ⟨O,W,oo,ko,smooth,inside⟩:=H.actualS1_raw_compact_physical_footprint_has_one_smooth_original_future_observer_on_an_open_room (q '' K) (kc.image qc)
  let h:=fun m:X=>if q m∈O then (-H.g (q m) (W (q m)) ((B m).phase true).2)⁻¹ else 1
  have r(m:X)(hm:q m∈O):h m=(-H.g (q m) (W (q m)) ((B m).phase true).2)⁻¹:=if_pos hm
  have hp(m:X):0<h m:=by
    by_cases hm:q m∈O
    · rw [r m hm];exact inv_pos.mpr (neg_pos.mpr (original_observer_pairs_strictly_negatively_with_the_actual_marked_outgoing_axis (B m) _ (inside _ hm)))
    · simp only [h,if_neg hm,zero_lt_one]
  refine ⟨O,W,h,oo,ko,smooth,inside,hp,r,?_,every_chosen_physical_registration_has_its_true_all_time_normal_system H B,?_⟩
  · intro m hm
    let a:=H.g (q m) (W (q m)) ((B m).phase true).2
    have nz:a≠0:=(original_observer_pairs_strictly_negatively_with_the_actual_marked_outgoing_axis (B m) _ (inside _ hm)).ne
    change H.g (q m) (W (q m)) ((h m) • ((B m).phase true).2)= -1
    let G:ChartBilinear:=H.g (q m)
    change (G (W (q m))) ((h m) • ((B m).phase true).2)= -1
    rw [(G (W (q m))).map_smul,smul_eq_mul,r m hm]
    change (-a)⁻¹*a= -1
    field_simp [nz]
  · intro l A hit Y I J col
    obtain ⟨j0,_,js,_⟩:=A.room.the_true_common_lip_and_its_native_physical_angular_projection_are_smooth_reciprocal_readers_of_exactly_the_selected_double_stratum A.side A.sideRead
    have z:Tendsto J (𝓝 0) (𝓝 (q l)):=by
      calc
        Filter.map J (𝓝 0) ≤ 𝓝 (J 0):=js.self_of_nhds.1.continuousAt.tendsto
        _=𝓝 (q l):=congrArg (fun p:M=>𝓝 p) j0
    have live:=z.eventually (oo.eventually_mem hit)
    have native:=near_every_actual_separated_bifurcation_origin_the_two_true_smooth_off_center_columns_after_observer_normalization_are_exactly_the_arbitrary_moving_registration_of_the_same_separated_label A
    filter_upwards [live,native] with y inO atY
    intro m proj side
    have hO:q m∈O:=proj.symm ▸ inO
    rw [r m hO]
    exact (atY m.val proj side (B m)).2 (W (q m))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_compact_set_of_the_original_separated_bifurcation_surface_has_one_positive_observer_gauge_on_its_actual_moving_axes_with_one_all_time_true_boost_system
