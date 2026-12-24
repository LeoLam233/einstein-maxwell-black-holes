import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_PHYSICAL_TRANSVERSE_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_NULL_NONORTHOGONAL_SMOOTH
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The observer may be any smooth timelike local choice meeting the
same true radical transversally. The resulting physical N is chart-free. -/
theorem ClassificationInput.other_end_actual_canonical_physical_past_transverse_is_jointly_smooth_in_its_native_slots
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (b:P→M) (k X Y W:(r:P)→TVec (b r)) (r:P) (j:M)
    (hb:ContinuousAt b r) (hs:b r∈(extChartAt STModel j).source)
    (hx:ContDiffAt ℝ ∞ (fun t:P => (extChartAt STModel j) (b t)) r)
    (hk:ContDiffAt ℝ ∞ (fun t:P => chartForward j (b t) (k t)) r)
    (hX:ContDiffAt ℝ ∞ (fun t:P => chartForward j (b t) (X t)) r)
    (hY:ContDiffAt ℝ ∞ (fun t:P => chartForward j (b t) (Y t)) r)
    (hW:ContDiffAt ℝ ∞ (fun t:P => chartForward j (b t) (W t)) r)
    (hPair:H.g (b r) (k r) (W r)≠0) (hGram:horizonScreenGramDet (H.g (b r)) (X r) (Y r)≠0) :
    ContDiffAt ℝ ∞ (fun t:P => chartForward j (b t) (H.originalHorizonPhysicalTransverse (b t) (k t) (X t) (Y t) (W t))) r := by
  let p:=b r
  let e:=extChartAt STModel j
  let B:=fun t:P => chartB (coordTensor H.g j) (e (b t))
  let f:=chartForward j p
  have hB : ContDiffAt ℝ ∞ B r := ((actualChartB_smooth H.g H.g_smooth j).contDiffAt
    ((isOpen_extChartAt_target j).mem_nhds (e.map_source hs))).comp (f:=fun t:P => e (b t)) r hx
  have hRead (v w:TVec p) : B r (f v) (f w)=H.g p v w := by
    change chartB (coordTensor H.g j) (e p) (chartForward j p v) (chartForward j p w)=H.g p v w
    rw [chartB_read_at_source H.g j p hs,chartBackward_forward j p hs v,chartBackward_forward j p hs w]
  have hh : B r (f (k r)) (f (W r))≠0 := (hRead (k r) (W r)).trans_ne hPair
  have hg : horizonScreenGramDet (B r) (f (X r)) (f (Y r))≠0 := by
    unfold horizonScreenGramDet
    rw [hRead,hRead,hRead]
    exact hGram
  have hSm:=horizon_generator_null_nonorthogonal_smooth B (fun t:P => chartForward j (b t) (k t))
    (fun t:P => chartForward j (b t) (X t)) (fun t:P => chartForward j (b t) (Y t))
    (fun t:P => chartForward j (b t) (W t)) hB hk hX hY hW hh hg
  apply hSm.congr_of_eventuallyEq
  filter_upwards [hb.preimage_mem_nhds ((isOpen_extChartAt_source j).mem_nhds hs)] with t ht
  exact H.original_horizon_physical_transverse_written j (b t) ht (k t) (X t) (Y t) (W t)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_canonical_physical_past_transverse_is_jointly_smooth_in_its_native_slots
