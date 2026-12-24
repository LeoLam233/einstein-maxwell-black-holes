import TOD6_OTHER_END_ACTUAL_ONE_GLOBAL_MARKED_GAP_READS_THE_FIXED_SMOOTH_FORMULA_ON_EACH_CORNER_GERM_R2
import TOD6_OTHER_END_ACTUAL_ACTUAL_CORNER_CURVE_UNIFORM_CARTESIAN_ACCELERATION_AND_LOG_GAP_PRICE_R3
import TOD6_OTHER_END_ACTUAL_INTRINSIC_MARKED_UNIT_ARC_STAYS_IN_BOTH_FIXED_ORIGINAL_SHEETS
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- A single positive distance per genuine labelled point in the
remote region. Its square is the physical gap and every entering
marked arc differentiates the same function, even across a chart
change; no independent scalar profile is introduced. -/
theorem OriginalKIDEndContext.other_end_actual_one_original_gap_has_its_physical_value_and_log_price_on_true_arcs
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∃ C>0, ∀ x₀ : Q.raw.outside, ∀ s : ℝ,
      ∃ d : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside) → ℝ,
      (∀ B : OtherEndOriginalCornerSheetRoom Q x₀ s, R<‖B.c.x‖ →
        Q.raw.otherEndActualCutBilinear Q.selectedEnd B.c.x (B.c.v-B.c.w) (B.c.v-B.c.w)<1 →
        0<d B.c.l ∧ (d B.c.l)^2=
          Q.raw.otherEndActualCutBilinear Q.selectedEnd B.c.x (B.c.v-B.c.w) (B.c.v-B.c.w)) ∧
      ∀ A : ℝ, R≤A → ∀ (c : ℝ→SpaceModel) (l : ℝ→OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)) (t : ℝ),
        OtherEndOriginalSmallMarkedArcAt Q x₀ s A c l t →
        ∃ D, HasDerivAt (fun z => Real.log (d (l z))) D t ∧
          |D|≤C*‖c t‖^(-1-Q.selectedEnd.exponent) := by
  obtain ⟨a,ha,hGerm⟩ := Q.other_end_actual_intrinsic_label_gap_has_its_fixed_native_formula_on_the_joint_marked_corner_germ
  obtain ⟨b,_,C,hC,hRate⟩ := Q.other_end_actual_physical_corner_coordinate_acceleration_and_log_gap_have_uniform_AF_price
  obtain ⟨e,_,hZero⟩ := Q.other_end_actual_intrinsic_marked_arc_at_a_corner_lies_in_its_two_fixed_sheets
  obtain ⟨f,_,hRead⟩ := Q.other_end_actual_native_block_symm_inv_and_metric_read
  obtain ⟨k,_,hF⟩ := Q.raw.other_end_arbitrary_metricFloor Q.selectedEnd
  let R := max (max (max a b) (max e f)) k
  have hA : a≤R := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hB : b≤R := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hE : e≤R := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hF' : f≤R := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hK : k≤R := le_max_right _ _
  refine ⟨R,ha.trans hA,C,hC,?_⟩
  intro x₀ s
  obtain ⟨Z,hZ,hG⟩ := hGerm x₀ s
  let d := fun m => Real.sqrt (endMatrixPair (Q.endMetric (Z m).1) (Z m).2 (Z m).2)
  refine ⟨d,?_,?_⟩
  · intro B hx hSm
    have hX := hZ B (hA.trans_lt hx) hSm
    let h := Q.raw.otherEndActualCutBilinear Q.selectedEnd B.c.x
    have hNeg : h (B.c.w-B.c.v) (B.c.w-B.c.v)=h (B.c.v-B.c.w) (B.c.v-B.c.w) := by
      calc
        _=h (-(B.c.v-B.c.w)) (-(B.c.v-B.c.w)) := by rw [neg_sub]
        _=_ := by simp only [map_neg,LinearMap.neg_apply,neg_neg]
    have hNe : B.c.v-B.c.w ≠ 0 := sub_ne_zero.mpr B.c.data.2.2.1
    have hp := hF B.c.x (hK.trans_lt hx) (B.c.v-B.c.w)
    rw [←Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric] at hp
    have hPos : 0<h (B.c.v-B.c.w) (B.c.v-B.c.w) :=
      (show (0:ℝ)<(1/2)*‖B.c.v-B.c.w‖^2 by positivity).trans_le hp
    have hd : d B.c.l=Real.sqrt (h (B.c.v-B.c.w) (B.c.v-B.c.w)) := by
      dsimp only [d]
      rw [hX,(hRead _ (hF'.trans_lt hx)).2.2.2,hNeg]
    rw [hd]
    exact ⟨Real.sqrt_pos.mpr hPos,Real.sq_sqrt hPos.le⟩
  · intro A hRA c l t ht
    obtain ⟨hFar,_,B,hx,hl,hSm⟩ := ht.2.2.self_of_nhds
    have hX : R<‖B.c.x‖ := hx.symm ▸ hRA.trans_lt hFar
    have hJ := hG B (hA.trans_lt hX) hSm
    have hMap : Tendsto (fun z => (c z,l z)) (𝓝 t) (𝓝 (B.c.x,B.c.l)) := by
      rw [hx,hl]
      exact ht.1.continuousAt.prodMk ht.2.1
    obtain ⟨_,D,hd,hBound⟩ := hRate x₀ s B (hB.trans_lt hX) hSm c t hx.symm ht.1
      (hZero x₀ s A c l t ht B hx hl (hE.trans_lt hX) hSm)
      (ht.2.2.mono (fun _ z => z.2.1))
    refine ⟨D,hd.congr_of_eventuallyEq ?_,hx ▸ hBound⟩
    filter_upwards [hMap.eventually hJ,ht.2.2] with z hForm hTrue
    obtain ⟨D',hP,hL,hS⟩ := hTrue.2.2
    have hZ' := hForm D' hP hL hS
    dsimp only [d]
    rw [hZ']

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_one_original_gap_has_its_physical_value_and_log_price_on_true_arcs
