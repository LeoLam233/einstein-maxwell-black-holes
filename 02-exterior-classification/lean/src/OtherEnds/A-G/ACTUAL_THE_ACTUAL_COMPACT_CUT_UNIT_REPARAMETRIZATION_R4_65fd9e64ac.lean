import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_AUXILIARY_UNIT_HORIZON_FLOW_HAS_A_SINGLE_NATIVE_NONAFFINITY_SCALAR_IN_ALL_ITS_PHYSICAL_CHARTS
import TOD6_HORIZON_ACTUAL_ORIGINAL_UNIT_NULL_PHASE_FUTURE_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 4300
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A true all-time unit geodesic already produces its own scalar
connection recurrence and that scalar agrees in all charts. -/
theorem ClassificationInput.other_end_actual_every_full_physical_auxiliary_unit_null_orbit_owns_its_continuous_real_connection_recurrence
    (H:ClassificationInput (M:=M) (S:=S)) (O:(q:M)→TVec q) (B:Set M)
    (hO:∀ p:M,∀ z∈(extChartAt STModel p).target,ContDiffAt ℝ ∞ (writtenTime O p) z)
    (hT:∀ q∈B,H.g q (O q) (O q)<0) (c:ℝ→M×SpaceTimeModel)
    (hN:∀ t,H.OriginalNormalizedNullAt O c t) (hU:∀ t,(⟨c t⟩:OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase O B) :
    ∃ rawRate:ℝ→ℝ,Continuous rawRate ∧ ∀ t:ℝ,∀ j:M,(c t).1∈(extChartAt STModel j).source →
      let x:=fun s:ℝ => (phaseIn j (c s)).1
      let v:=fun s:ℝ => (phaseIn j (c s)).2
      let G:=coordTensor H.g j
      rawRate t=horizonNullAuxiliarySpeedCorrection G (H.originalAuxiliaryNullMetric O j) (x t) (v t) ∧
      HasDerivAt x (v t) t ∧ HasDerivAt v (rawRate t • v t-chartGamma G (x t) (v t) (v t)) t := by
  let J:=fun (p:M) (q:GeodesicState) => horizonNullAuxiliarySpeedCorrection (coordTensor H.g p) (H.originalAuxiliaryNullMetric O p) q.1 q.2
  let rawRate:=fun t:ℝ => J (c t).1 (phaseIn (c t).1 (c t))
  have hA (t:ℝ) (p:M) (hp:(c t).1∈(extChartAt STModel p).source) :
      ContDiffAt ℝ ∞ (H.originalAuxiliaryNullMetric O p) (phaseIn p (c t)).1 :=
    H.original_auxiliary_metric_smooth_at_actual_observer_point O hO (hT _ (hU t).1) p hp
  have hOne (t:ℝ) (p:M) (hp:(c t).1∈(extChartAt STModel p).source) :
      H.originalAuxiliaryNullMetric O p (phaseIn p (c t)).1 (phaseIn p (c t)).2 (phaseIn p (c t)).2=1 :=
    ((H.original_aux_unit_null_phase_written_slots O p ⟨c t⟩ hp B).mp (hU t)).2.1
  have hPos (t:ℝ) (p:M) (hp:(c t).1∈(extChartAt STModel p).source) :
      0<H.originalAuxiliaryNullMetric O p (phaseIn p (c t)).1 (phaseIn p (c t)).2 (phaseIn p (c t)).2 :=
    (hOne t p hp).symm ▸ zero_lt_one
  have hEq (t:ℝ) (p:M) (hp:(c t).1∈(extChartAt STModel p).source) : rawRate t=J p (phaseIn p (c t)) :=
    H.other_end_actual_original_native_unit_null_clock_reads_one_physical_nonaffinity_in_any_two_original_charts O c t
      (hN t) (c t).1 p (mem_extChartAt_source _) hp (fun j hj => (hA t j hj).differentiableAt (by norm_num))
      (hPos t _ (mem_extChartAt_source _))
  refine ⟨rawRate,?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro t
    let p:=(c t).1
    let e:=extChartAt STModel p
    let q:=phaseIn p (c t)
    let G:=coordTensor H.g p
    let A:=H.originalAuxiliaryNullMetric O p
    have hp : (c t).1∈e.source := mem_extChartAt_source p
    have ha : ContDiffAt ℝ ∞ A q.1 := hA t p hp
    have hΓ : ContinuousAt (chartGamma G) q.1 := (actualChartGamma_smooth H.g H.g_smooth H.lorentz p).continuousOn.continuousAt
      ((isOpen_extChartAt_target p).mem_nhds (e.map_source hp))
    have hq : q.1 ∈ (extChartAt STModel p).target := (extChartAt STModel p).map_source hp
    have hOpen : IsOpen (extChartAt STModel p).target := isOpen_extChartAt_target p
    let Bx := chartB (coordTensor H.g p)
    let V := writtenTime O p
    let P := fun z => Bx z (V z) (V z)
    have hqV : P q.1 < 0 := by
      change chartB (coordTensor H.g p) (extChartAt STModel p p)
        (writtenTime O p (extChartAt STModel p p)) (writtenTime O p (extChartAt STModel p p)) < 0
      have hWritten : writtenTime O p (extChartAt STModel p p) = chartForward p p (O p) :=
        horizon_frame_written_generator_physical_read O p p hp
      rw [hWritten,chartB_read_at_source H.g p p hp]
      exact lt_of_eq_of_lt (congrArg₂ (fun v w : TVec p => H.g p v w)
        (chartBackward_forward p p hp (O p)) (chartBackward_forward p p hp (O p))) (hT p (hU t).1)
    have hB := actualChartB_smooth H.g H.g_smooth p
    have hPc : ContinuousAt P q.1 :=
      ((((hB.contDiffAt (hOpen.mem_nhds hq)).clm_apply (hO p _ hq)).clm_apply (hO p _ hq))).continuousAt
    have hEvent : ∀ᶠ z in 𝓝 q.1, z ∈ (extChartAt STModel p).target := hOpen.mem_nhds hq
    have hVk : ∀ᶠ z in 𝓝 q.1, z ∈ (extChartAt STModel p).target ∧ P z < 0 :=
      hEvent.and (hPc.eventually (Iio_mem_nhds hqV))
    have hNear : ∀ᶠ z in 𝓝 q.1, DifferentiableAt ℝ (H.originalAuxiliaryNullMetric O p) z := by
      filter_upwards [hVk] with z hz
      exact (horizon_auxiliary_observer_form_smooth_at Bx V z
        (hB.contDiffAt (hOpen.mem_nhds hz.1)) (hO p z hz.1) hz.2.ne).differentiableAt (by simp)
    have hv : ContinuousAt (fun z:GeodesicState => z.2) q := continuous_snd.continuousAt
    have hW:=ha.continuousAt.comp (f:=Prod.fst) (continuous_fst.continuousAt (x:=q))
    have hJ:=(hΓ.comp (f:=Prod.fst) (continuous_fst.continuousAt (x:=q))).clm_apply hv
    have h₁:=(hW.clm_apply (hJ.clm_apply hv)).clm_apply hv
    have h₂ : ContinuousAt (fun z:GeodesicState => fderiv ℝ A z.1 z.2 z.2 z.2) q :=
      (horizon_auxiliary_directional_jet_smooth_from_scalar A q hNear (fun i j =>
        (ha.clm_apply (contDiffAt_const (c:=eAxis i))).clm_apply (contDiffAt_const (c:=eAxis j)))).continuousAt
    have h₃:=(hW.clm_apply hv).clm_apply hv
    have hC : ContinuousAt (J p) q := (h₁.sub (h₂.div_const 2)).div h₃ (hPos t p hp).ne'
    have hV:=((hN t).2 p hp).continuousAt
    apply (hC.comp (f:=phaseIn p ∘ c) hV).congr_of_eventuallyEq
    filter_upwards [(hN t).1.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hp)] with r hr
    change rawRate r=J p (phaseIn p (c r))
    exact hEq r p hr
  · intro t j hj
    dsimp only
    have hx:=(hN t).2 j hj
    refine ⟨hEq t j hj,hx.fst,?_⟩
    rw [hEq t j hj]
    exact hx.snd

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_every_full_physical_auxiliary_unit_null_orbit_owns_its_continuous_real_connection_recurrence
