import TOD6_OTHER_END_ACTUAL_EVERY_RADIAL_CROSS_SLOT_OF_THE_ACTUAL_FOUR_COLUMN_METRIC_ON_ONE_SIGNED_NULL_AFFINE_FLIGHT_IS_CONSTANT_FROM_ITS_OWN_FIRST_DISK_TO_EACH_TRUE_INTERIOR_HEIGHT
import TOD6_OTHER_END_ACTUAL_ON_A_COMMON_REAL_ORDINARY_TUBE_THE_INTRINSIC_RADIAL_RADIAL_METRIC_HAS_A_GENUINE_FOUR_PARAMETER_ZERO_GERM_AT_EVERY_GENERATOR_TIME_AND_HEIGHT_NOT_JUST_ZERO_ALONG_ONE_GEODESIC_R2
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

def ClassificationInput.OwnsActualMarkedRadialCrossConstancy
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (L W:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel):Prop:=
  ∃ δ>0,∀ w:ℝ×(ℝ×ℝ),‖w‖<δ → ∀ z:P,∀ v:OriginalGeneratorTubeParameters,
    let F:=H.originalMarkedOrbitTube (γ z) L W (E z)
    let n:OriginalGeneratorTubeParameters:=(1,(0,0))
    H.originalIntrinsicTwoSlot F (w.1,(w.2,0)) v n=H.originalIntrinsicTwoSlot F (0,(w.2,0)) v n

theorem ClassificationInput.other_end_actual_the_original_normal_flights_preserve_every_intrinsic_radial_cross_slot_of_the_marked_tube_on_one_common_signed_width
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (L W:(q:M)→TVec q)
    (E:P→Fin 2→ℝ→SpaceTimeModel) (hF:H.OwnsActualSecondStageRadialFlights γ L W E)
    (hA:H.OwnsActualAllTimeOriginalTubeAtlas γ L W E) (hN:H.OwnsIntrinsicOpenRadialNullGerms γ L W E):
    H.OwnsActualMarkedRadialCrossConstancy γ L W E:=by
  obtain ⟨R,d,hR,hd,hFlight⟩:=hF
  obtain ⟨I,η,_,_,hη,_,_,hAt⟩:=hA
  obtain ⟨ν,hν,hG⟩:=hN
  let δ:=min (min R d) (min η ν)
  have hδ:0<δ:=lt_min (lt_min hR hd) (lt_min hη hν)
  refine ⟨δ,hδ,?_⟩
  rintro ⟨r,a⟩ hw z v
  have hm:max |r| ‖a‖<δ:=by simpa only [Prod.norm_def,Real.norm_eq_abs] using hw
  have ha:‖a‖<R:=(max_lt_iff.mp hm).2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hr:|r|<d:=(max_lt_iff.mp hm).1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hsmall(t:ℝ)(ht:|t|≤|r|):‖((t,a):ℝ×(ℝ×ℝ))‖<δ:=by
    simpa only [Prod.norm_def,Real.norm_eq_abs] using (max_le_max_right ‖a‖ ht).trans_lt hm
  let F:=H.originalMarkedOrbitTube (γ z) L W (E z)
  obtain ⟨j,c,hc,_,hLine⟩:=hFlight z a ha.le
  apply H.other_end_actual_the_same_interior_signed_normal_flight_preserves_every_genuine_radial_cross_pairing_between_its_center_and_its_endpoint
    F a 0 r d j c hc hLine hr v
  · intro t ht
    obtain ⟨k,_,hS,_⟩:=hAt (t,a) ((hsmall t ht).trans_le ((min_le_right _ _).trans (min_le_left _ _))) z 0
    exact ⟨γ k 0,hS⟩
  · intro t ht
    exact hG z (t,(a,0)) ((hsmall t ht).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_original_normal_flights_preserve_every_intrinsic_radial_cross_slot_of_the_marked_tube_on_one_common_signed_width
