import TOD6_OTHER_END_ACTUAL_C30R_THE_VELOCITY_IN_THE_JOINT_AFFINE_CHART_AND_THE_REAL_FIXED_ANGLE_CURVE_OF_THE_SELECTED_ORDINARY_SHEET_ARE_THE_SAME_ORIGINAL_MAXIMAL_PHASE_ON_A_FULL_NEIGHBORHOOD_R4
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

theorem OriginalNormalizedSmoothNullLeafRoom.the_same_original_ordinary_time_and_angle_reader_reconstructs_every_true_nearby_horizon_event_and_is_continuous_at_all_nearby_receiving_centers
    {H:ClassificationInput (M:=M) (S:=S)} {p:M}(A:OriginalNormalizedSmoothNullLeafRoom H p)(ord:p∈H.Hplus):
    let J:=A.actualTimeAngleSweep
    let R:=fun x:M=>((A.read x).1,(A.read x).2.1)
    ∀ᶠ c:OriginalOneSheetWidePlane in 𝓝 0,R (J c)=c ∧ ContinuousAt R (J c) ∧
      ∀ᶠ x in 𝓝 (J c),x∈H.HplusClosed→J (R x)=x:=by
  intro J R
  let L:=fun v:OriginalOneSheetWidePlane=>(v.1,(v.2,(0:ℝ)))
  have ls:ContDiff ℝ ∞ L:=contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have lt:Tendsto L (𝓝 0) (𝓝 0):=ls.continuous.continuousAt.tendsto
  have jt:Tendsto J (𝓝 0) (𝓝 p):=(show J 0=p from A.to_zero) ▸
    (A.the_sweep_of_this_specific_normalized_ordinary_room_reads_its_same_physical_angular_metric_at_every_nearby_clock_and_annihilates_arbitrary_clock_components_in_both_slots ord).self_of_nhds.1.continuousAt.tendsto
  have rt:Tendsto A.read (𝓝 p) (𝓝 (0:OriginalGeneratorTubeParameters)):=A.read_center ▸ A.smooth_read.self_of_nhds.continuousAt.tendsto
  have all:∀ᶠ x in 𝓝 p,x∈H.HplusClosed→J (R x)=x:=by
    filter_upwards [A.event_inverse,rt.eventually A.native_face] with x back face hx
    have h:(A.read x).2.2=0:=face.2.1.mp (back.symm ▸ hx)
    have eqn:((A.read x).1,((A.read x).2.1,(0:ℝ)))=A.read x:=
      Prod.ext rfl (Prod.ext rfl h.symm)
    exact (congrArg A.toPhysical eqn).trans back
  filter_upwards [lt.eventually A.native_face,jt.eventually A.smooth_read,jt.eventually (eventually_eventually_nhds.mpr all)] with c face sm around
  exact ⟨congrArg (fun x:OriginalGeneratorTubeParameters=>(x.1,x.2.1)) face.1,sm.continuousAt.fst.prodMk sm.continuousAt.snd.fst,around⟩
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.the_same_original_ordinary_time_and_angle_reader_reconstructs_every_true_nearby_horizon_event_and_is_continuous_at_all_nearby_receiving_centers
