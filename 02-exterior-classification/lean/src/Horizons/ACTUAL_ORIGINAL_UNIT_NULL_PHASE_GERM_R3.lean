import TOD6_HORIZON_ACTUAL_ORIGINAL_POSITIVE_SHORT_SHIFT_GERMS_R2
import TOD6_HORIZON_ACTUAL_ORIGINAL_UNIT_NULL_PHASE_COMPACT_R2
import TOD6_HORIZON_ACTUAL_COFINAL_SHIFT_MINIMAL_COMPACT

open Set Filter Function Metric
open scoped Topology Manifold ContDiff NNReal
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The chosen physical observer on the genuine compact base
supplies the original auxiliary C∞ metric germ and a uniform
comparison room at every limiting phase. -/
theorem ClassificationInput.original_unit_null_physical_phase_actual_germ
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M) → TVec x)
    (K : Set M)
    (hV : ∀ p z, z ∈ (extChartAt STModel p).target → ContDiffAt ℝ ∞ (writtenTime O p) z)
    (hT : ∀ x ∈ K, H.g x (O x) (O x) < 0)
    (c : ℝ → M × SpaceTimeModel) (h : ∀ t > 0, H.OriginalNormalizedNullAt O c t)
    (y : OriginalHorizonPhase M) (hy : y ∈ H.originalAuxUnitNullPhysicalPhase O K) :
    ∃ (p : M) (U : Set (OriginalHorizonPhase M)) (τ : ℝ)
      (F : GeodesicState × ℝ → GeodesicState), y.raw.1 ∈ (extChartAt STModel p).source ∧ IsOpen U ∧ y ∈ U ∧ 0 < τ ∧
      ∀ w ∈ U, ∀ s ∈ Ioo (-τ) τ,
        (F (phaseIn p w.raw,s)).1 ∈ (extChartAt STModel p).target ∧
        HasDerivAt (fun v => F (phaseIn p w.raw,v))
          (horizonNullNormalizedField (coordTensor H.g p) (H.originalAuxiliaryNullMetric O p)
            (F (phaseIn p w.raw,s))) s ∧
        HorizonActualCofinalShift (fun t => ⟨c t⟩) s w ⟨phaseOut p (F (phaseIn p w.raw,s))⟩ := by
  let p := y.raw.1
  let q := phaseIn p y.raw
  have hp : y.raw.1 ∈ (extChartAt STModel p).source := mem_extChartAt_source p
  have hq : q.1 ∈ (extChartAt STModel p).target := (extChartAt STModel p).map_source hp
  have hOpen : IsOpen (extChartAt STModel p).target := isOpen_extChartAt_target p
  let B := chartB (coordTensor H.g p)
  let V := writtenTime O p
  let P := fun z => B z (V z) (V z)
  have hqV : P q.1 < 0 := by
    change chartB (coordTensor H.g p) (extChartAt STModel p p)
      (writtenTime O p (extChartAt STModel p p)) (writtenTime O p (extChartAt STModel p p)) < 0
    have hWritten : writtenTime O p (extChartAt STModel p p) = chartForward p p (O p) :=
      horizon_frame_written_generator_physical_read O p p hp
    rw [hWritten,chartB_read_at_source H.g p p hp]
    exact lt_of_eq_of_lt (congrArg₂ (fun v w : TVec p => H.g p v w)
      (chartBackward_forward p p hp (O p)) (chartBackward_forward p p hp (O p))) (hT p hy.1)
  have hB := actualChartB_smooth H.g H.g_smooth p
  have hPc : ContinuousAt P q.1 :=
    ((((hB.contDiffAt (hOpen.mem_nhds hq)).clm_apply (hV p _ hq)).clm_apply (hV p _ hq))).continuousAt
  have hEvent : ∀ᶠ z in 𝓝 q.1, z ∈ (extChartAt STModel p).target := hOpen.mem_nhds hq
  have hVk : ∀ᶠ z in 𝓝 q.1, z ∈ (extChartAt STModel p).target ∧ P z < 0 :=
    hEvent.and (hPc.eventually (Iio_mem_nhds hqV))
  have hNear : ∀ᶠ z in 𝓝 q.1, DifferentiableAt ℝ (H.originalAuxiliaryNullMetric O p) z := by
    filter_upwards [hVk] with z hz
    exact (horizon_auxiliary_observer_form_smooth_at B V z
      (hB.contDiffAt (hOpen.mem_nhds hz.1)) (hV p z hz.1) hz.2.ne).differentiableAt (by simp)
  have hA : ContDiffAt ℝ ∞ (H.originalAuxiliaryNullMetric O p) q.1 :=
    horizon_auxiliary_observer_form_smooth_at B V q.1 (hB.contDiffAt (hOpen.mem_nhds hq))
      (hV p _ hq) hqV.ne
  have hΓ := (actualChartGamma_smooth H.g H.g_smooth H.lorentz p).contDiffAt (hOpen.mem_nhds hq)
  have hPos : 0 < H.originalAuxiliaryNullMetric O p q.1 q.2 q.2 := by
    rw [((H.original_aux_unit_null_phase_written_slots O p y hp K).mp hy).2.1]
    norm_num
  have hF : ContDiffAt ℝ 1
      (horizonNullNormalizedField (coordTensor H.g p) (H.originalAuxiliaryNullMetric O p)) q :=
    (horizon_null_normalized_field_smooth_at (coordTensor H.g p) (H.originalAuxiliaryNullMetric O p)
      q hΓ hA hNear hPos).of_le (by simp)
  obtain ⟨L,J,hJ,hLip⟩ := hF.exists_lipschitzOnWith
  obtain ⟨r,hr,hSub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hJ ((hOpen.preimage continuous_fst).mem_nhds hq))
  obtain ⟨U,τ,F,hh⟩ := H.original_horizon_actual_positive_short_shift_germs O c h p y hp
    (ball q r) isOpen_ball (mem_ball_self hr) (fun z hz => (hSub hz).2) L
    (hLip.mono (hSub.trans inter_subset_left)) hΓ hA hNear hPos
  exact ⟨p,U,τ,F,hp,hh⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_unit_null_physical_phase_actual_germ
