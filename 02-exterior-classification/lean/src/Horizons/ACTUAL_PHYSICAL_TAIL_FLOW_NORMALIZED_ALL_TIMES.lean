import TOD6_HORIZON_ACTUAL_ORIGINAL_UNIT_NULL_PHASE_GERM_R3
import TOD6_HORIZON_ACTUAL_COFINAL_FLOW_NULL_ALL_TIMES

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The actual flow on the cofinal limit consists of normalized
null geodesics for the same original metric at every time. -/
theorem ClassificationInput.original_physical_tail_flow_normalized_all_times
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M) → TVec x)
    (K : Set M)
    (hV : ∀ p z, z ∈ (extChartAt STModel p).target → ContDiffAt ℝ ∞ (writtenTime O p) z)
    (hT : ∀ x ∈ K, H.g x (O x) (O x) < 0)
    (c : ℝ → M × SpaceTimeModel) (h : ∀ t > 0, H.OriginalNormalizedNullAt O c t)
    (hSub : ∀ y ∈ horizonActualOneSidedPhaseTail (fun s => (⟨c s⟩ : OriginalHorizonPhase M)),
      y ∈ H.originalAuxUnitNullPhysicalPhase O K)
    (φ : StationaryFlow (horizonActualOneSidedPhaseTail (fun s => (⟨c s⟩ : OriginalHorizonPhase M))))
    (hφ : ∀ s x, HorizonActualCofinalShift (fun t => (⟨c t⟩ : OriginalHorizonPhase M)) s
      x.val (φ.eval s x).val) :
    ∀ x t, H.OriginalNormalizedNullAt O (fun s => (φ.eval s x).val.raw) t := by
  apply H.original_horizon_phase_flow_null_all_times O φ (fun x => x.val.raw)
  intro y
  have hy := hSub y.val y.property
  obtain ⟨p,U,τ,F,hp,_hU,hyU,hτ,hG⟩ :=
    H.original_unit_null_physical_phase_actual_germ O K hV hT c h y.val hy
  let f := fun s => F (phaseIn p y.val.raw,s)
  have hSym (j : M) (u v : SpaceTimeModel) :
      H.originalAuxiliaryNullMetric O j (phaseIn j y.val.raw).1 u v =
        H.originalAuxiliaryNullMetric O j (phaseIn j y.val.raw).1 v u := by
    unfold ClassificationInput.originalAuxiliaryNullMetric
    simp only [horizon_auxiliary_observer_form_apply]
    have he := chartB_symm H.g H.lorentz j (phaseIn j y.val.raw).1 u v
    rw [he]
    ring
  have hDiff (j : M) (hj : y.val.raw.1 ∈ (extChartAt STModel j).source) :
      DifferentiableAt ℝ (H.originalAuxiliaryNullMetric O j) (phaseIn j y.val.raw).1 := by
    let z := (phaseIn j y.val.raw).1
    have hz : z ∈ (extChartAt STModel j).target := (extChartAt STModel j).map_source hj
    have hOpen : IsOpen (extChartAt STModel j).target := isOpen_extChartAt_target j
    have ht : chartB (coordTensor H.g j) z (writtenTime O j z) (writtenTime O j z) < 0 := by
      change chartB (coordTensor H.g j) (extChartAt STModel j y.val.raw.1)
        (writtenTime O j (extChartAt STModel j y.val.raw.1))
        (writtenTime O j (extChartAt STModel j y.val.raw.1)) < 0
      have hRw : writtenTime O j (extChartAt STModel j y.val.raw.1) = chartForward j y.val.raw.1 (O y.val.raw.1) :=
        horizon_frame_written_generator_physical_read O j _ hj
      rw [hRw,chartB_read_at_source H.g j _ hj]
      exact lt_of_eq_of_lt (congrArg₂ (fun u v : TVec y.val.raw.1 => H.g y.val.raw.1 u v)
        (chartBackward_forward j _ hj _) (chartBackward_forward j _ hj _)) (hT _ hy.1)
    exact (horizon_auxiliary_observer_form_smooth_at (chartB (coordTensor H.g j))
      (writtenTime O j) z ((actualChartB_smooth H.g H.g_smooth j).contDiffAt
        (hOpen.mem_nhds hz)) (hV j z hz) ht.ne).differentiableAt (by simp)
  have hPos : 0 < H.originalAuxiliaryNullMetric O p (phaseIn p y.val.raw).1 (phaseIn p y.val.raw).2
      (phaseIn p y.val.raw).2 := by
    rw [((H.original_aux_unit_null_phase_written_slots O p y.val hp K).mp hy).2.1]
    norm_num
  exact H.original_horizon_cofinal_flow_actual_null_at_zero O (fun s => ⟨c s⟩) φ hφ p y hp hDiff hSym
    hPos τ hτ f (fun s hs => (hG y.val hyU s hs).1)
    (fun s hs => (hG y.val hyU s hs).2.1) (fun s hs => (hG y.val hyU s hs).2.2)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_physical_tail_flow_normalized_all_times
