import TOD6_OTHER_END_ACTUAL_AT_AN_ACTUAL_NULL_RADIAL_FLIGHT_EVENT_THE_ZERO_GERM_OF_ITS_INTRINSIC_RR_SLOT_FORCES_THE_GENUINE_HEIGHT_DERIVATIVE_OF_EVERY_INTRINSIC_CROSS_SLOT_TO_VANISH_IN_THE_SAME_PHYSICAL_TUBE
import TOD6_OTHER_END_ACTUAL_THE_TRUE_RADIAL_FLIGHT_OF_THE_SECOND_EXPONENTIAL_HAS_VANISHING_PULLED_BACK_AFFINE_ACCELERATION_AT_EVERY_INTERIOR_HEIGHT_IN_ITS_ACTUAL_GEODESIC_CHART
import TOD6_HORIZON_GENERATOR_ORTHOGONALITY_ODE_R3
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

theorem ClassificationInput.other_end_actual_the_same_interior_signed_normal_flight_preserves_every_genuine_radial_cross_pairing_between_its_center_and_its_endpoint
    (H:ClassificationInput (M:=M) (S:=S)) (F:OriginalGeneratorTubeParameters→M) (a:ℝ×ℝ) (s r d:ℝ)
    (j:M) (c:ℝ→GeodesicState) (hc:TrueGeodesicArc (coordTensor H.g j) (extChartAt STModel j).target c (Icc (-d) d))
    (hLine:∀ t∈Icc (-d) d,F (t,(a,s))∈(extChartAt STModel j).source ∧ (extChartAt STModel j) (F (t,(a,s)))=(c t).1)
    (hr:|r|<d) (v:OriginalGeneratorTubeParameters) :
    let n:OriginalGeneratorTubeParameters:=(1,(0,0))
    (∀ t:ℝ,|t|≤|r| → ∃ p:M,(∀ᶠ y in 𝓝 (t,(a,s)),F y∈(extChartAt STModel p).source) ∧
      ContDiffAt ℝ (1+1) ((extChartAt STModel p) ∘ F) (t,(a,s))) →
    (∀ t:ℝ,|t|≤|r| → (fun y => H.originalIntrinsicTwoSlot F y n n)=ᶠ[𝓝 (t,(a,s))] 0) →
    H.originalIntrinsicTwoSlot F (r,(a,s)) v n=H.originalIntrinsicTwoSlot F (0,(a,s)) v n := by
  dsimp only
  intro hAt hZero
  let n:OriginalGeneratorTubeParameters:=(1,(0,0))
  let g:=fun t:ℝ => H.originalIntrinsicTwoSlot F (t,(a,s)) v n
  have hD(t:ℝ)(ht:|t|≤|r|):HasDerivAt g 0 t:=by
    obtain ⟨p,hS,hB⟩:=hAt t ht
    have hl:=abs_lt.mp (ht.trans_lt hr)
    have hj:=other_end_actual_C2_of_one_genuine_tube_room_is_C2_in_every_other_original_chart_at_that_event
      F (t,(a,s)) p j hS hB (hLine t ⟨hl.1.le,hl.2.le⟩).1
    have hAcc:=H.other_end_actual_genuine_second_exponential_geodesic_pays_zero_native_affine_acceleration_at_every_interior_displaced_height_in_its_written_flight_chart
      F a s t d j p c hc hLine (ht.trans_lt hr) hS hB
    exact H.other_end_actual_physical_null_radial_germ_and_its_affine_flight_pay_zero_true_intrinsic_height_derivative_for_every_cross_slot
      j F a s t v hj.1 hj.2 hAcc (hZero t ht)
  change g r=g 0
  rcases le_total 0 r with h|h
  · apply horizon_generator_scalar_constant_from_zero_deriv g 0 r h
    intro t ht
    exact hD t (by simpa only [abs_of_nonneg h,abs_of_nonneg ht.1] using ht.2)
  · symm
    apply horizon_generator_scalar_constant_from_zero_deriv g r 0 h
    intro t ht
    exact hD t (by simpa only [abs_of_nonpos h,abs_of_nonpos ht.2] using neg_le_neg ht.1)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_same_interior_signed_normal_flight_preserves_every_genuine_radial_cross_pairing_between_its_center_and_its_endpoint
