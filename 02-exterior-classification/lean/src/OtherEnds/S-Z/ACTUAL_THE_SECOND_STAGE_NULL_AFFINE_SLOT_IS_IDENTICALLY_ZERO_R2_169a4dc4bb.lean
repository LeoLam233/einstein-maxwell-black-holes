import TOD6_OTHER_END_ACTUAL_THE_TRUE_NULL_NORMAL_GEODESICS_THROUGH_THE_WHOLE_CLOSED_FIRST_SCREEN_DISK_OF_EVERY_ORIGINAL_MARK_HAVE_ONE_UNIFORM_UNSCALED_AFFINE_HEIGHT_AND_THE_EXACT_SAME_SECOND_EXPONENTIAL_EVENT_R3
import TOD6_OTHER_END_ACTUAL_A_TRUE_WRITTEN_RADIAL_FLIGHT_WITH_ITS_NULL_INITIAL_PHYSICAL_DIRECTION_FORCES_THE_INTRINSIC_RR_SLOT_OF_THIS_ACTUAL_TUBE_TO_VANISH_AT_EVERY_INTERIOR_HEIGHT_R2
import TOD6_OTHER_END_ACTUAL_THE_SAME_RAW_ORDINARY_NULL_ORBITS_OWN_THEIR_CANONICAL_TUBE_TRUE_DOC_HALF_AND_UNIFORM_STATIONARY_SQUARE_BARRIER_AT_ALL_REAL_TIMES_TOGETHER_WITH_THEIR_ORIGINAL_AFFINE_CLOCK_AND_DISK_RATE
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6900
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]



def ClassificationInput.originalIntrinsicRadialSlot (H:ClassificationInput (M:=M) (S:=S)) (F:OriginalGeneratorTubeParameters→M) (x:OriginalGeneratorTubeParameters):ℝ:=
  let n:OriginalGeneratorTubeParameters:=(1,(0,0))
  H.g (F x) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel F x n) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel F x n)

theorem ClassificationInput.other_end_actual_a_uniform_open_three_parameter_marked_disk_has_the_intrinsic_radial_radial_slot_identically_zero_from_its_own_null_flights
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (hF:H.OwnsActualSecondStageRadialFlights γ L W E) (hA:H.OwnsActualAllTimeOriginalTubeAtlas γ L W E)
    (hN:H.OwnsTrueOriginalTransverseAtAllMarkedTimes γ L W E):
    ∃ δ>0,∀ w:ℝ×(ℝ×ℝ),‖w‖<δ → ∀ z:P,
      H.originalIntrinsicRadialSlot (H.originalMarkedOrbitTube (γ z) L W (E z)) (w.1,(w.2,0))=0 := by
  obtain ⟨R,d,hR,hd,hFlight⟩:=hF
  obtain ⟨I,η,_,_,hη,_,_,hAtlas⟩:=hA
  obtain ⟨ν,hν,hTrans⟩:=hN
  let δ:=min (min R d) (min η ν)
  have hδ:0<δ:=lt_min (lt_min hR hd) (lt_min hη hν)
  refine ⟨δ,hδ,?_⟩
  intro w hw z
  rcases w with ⟨r,a⟩
  have hN':max |r| ‖a‖<δ:=by simpa only [Prod.norm_def,Real.norm_eq_abs] using hw
  have hR':‖a‖<R:=(max_lt_iff.mp hN').2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hd':|r|<d:=(max_lt_iff.mp hN').1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hν':‖a‖<ν:=(max_lt_iff.mp hN').2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hη':‖((r,a):ℝ×(ℝ×ℝ))‖<η:=hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  let Ψ:=H.originalMarkedOrbitTube (γ z) L W (E z)
  let b:=H.originalMarkedOrbitDisk (γ z) (E z) a 0
  let N:=H.originalMarkedOrbitTransverse (γ z) L W (E z) (a,0)
  obtain ⟨j,c,hc,hi,he⟩:=hFlight z a hR'.le
  obtain ⟨i,_,hS,_⟩:=hAtlas (r,a) hη' z 0
  have h0:(0:ℝ)∈Icc (-d) d:=⟨neg_nonpos.mpr hd.le,hd.le⟩
  have hb:Ψ (0,(a,0))=b:=H.original_marked_orbit_tube_at_zero_height_is_always_its_actual_first_exponential_disk (γ z) L W (E z) a 0
  have hj:b∈(extChartAt STModel j).source:=(congrArg (fun q:M => q∈(extChartAt STModel j).source) hb).mp (he 0 h0).1
  have hn:H.g b N N=0:=(hTrans a hν' z 0).2.2.2.2.2.2.1
  exact H.other_end_actual_one_genuine_extended_null_flight_of_the_second_exponential_pays_the_true_intrinsic_radial_radial_metric_at_every_interior_height
    Ψ a 0 r d j (γ i 0) b N hj hn hd c hc hi he hd' hS.1 hS.2
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_a_uniform_open_three_parameter_marked_disk_has_the_intrinsic_radial_radial_slot_identically_zero_from_its_own_null_flights
