import TOD6_HORIZON_GENERATOR_ACTUAL_FINITE_LIFT_WRITTEN_JET
import TOD6_HORIZON_GENERATOR_ACTUAL_TERMINAL_CONE_CLOCK_R8
import TOD6_HORIZON_GENERATOR_PIECEWISE_TAIL_AVOIDS_JUNCTIONS

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput.OriginalPiecewiseStrictPath
variable {H : ClassificationInput (M:=M) (S:=S)} {p q : H.outside}

/-- The original timelike path, not its possibly unextended lift,
selects one physical chart and one temporal covector on a cofinal
left interval at the true terminal parameter. -/
theorem cofinal_original_written_chart_clock
    (P : H.OriginalPiecewiseStrictPath p q) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) :
    let e := extChartAt STModel (P.c a)
    let F := e ∘ P.c
    ∃ b ∈ Ioo (0:ℝ) a, ∃ τ : SpaceTimeModel →L[ℝ] ℝ, ∃ K > (0:ℝ),
      ContinuousOn F (Icc b a) ∧ MapsTo P.c (Icc b a) e.source ∧
      ∀ t ∈ Ioo b a, t ∉ P.joints ∧ ∃ w, HasDerivAt F w t ∧ K*‖w‖ ≤ τ w := by
  dsimp only
  let j := P.c a
  let e := extChartAt STModel j
  let F := e ∘ P.c
  let G := coordTensor H.g j
  let V := writtenTime H.timeDirection j
  let O := e.target
  let z := e j
  have hj : j ∈ e.source := mem_extChartAt_source j
  have hz : z ∈ O := e.map_source hj
  have ho : IsOpen O := isOpen_extChartAt_target j
  have hC := actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous
    H.timelike_direction j (Subset.refl O)
  have hB : ContinuousAt (chartB G) z :=
    ((actualChartB_smooth H.g H.g_smooth j).continuousOn z hz).continuousAt (ho.mem_nhds hz)
  let τ := -((chartB G z).flip (V z))
  obtain ⟨K,hK,hCone⟩ := horizon_terminal_local_written_time_dominates_causal G O V hC hz ho hB
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.1.le,ha.2⟩
  have hPc : ContinuousWithinAt P.c (Icc 0 1) a := P.continuousOn a ha'
  have hSrc : ∀ᶠ t in 𝓝[Icc 0 1] a, P.c t ∈ e.source :=
    hPc.eventually ((isOpen_extChartAt_source j).mem_nhds hj)
  have hF : ContinuousWithinAt F (Icc 0 1) a :=
    ((continuousOn_extChartAt j).continuousAt ((isOpen_extChartAt_source j).mem_nhds hj)).comp_continuousWithinAt
      hPc
  have hNear : ∀ᶠ t in 𝓝[Icc 0 1] a,
      (P.c t ∈ e.source) ∧ ∀ v : SpaceTimeModel, ChartCausal G V (F t) v → K*‖v‖ ≤ τ v :=
    hSrc.and (hF.eventually hCone)
  obtain ⟨U,hUa,hU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hNear
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hUa
  obtain ⟨b₀,hb₀,hJ⟩ := horizon_actual_piecewise_terminal_avoids_junctions P.joints ha.1
  let b := max b₀ (a-ε/2)
  have hb : b ∈ Ioo (0:ℝ) a := ⟨hb₀.1.trans_le (le_max_left _ _),
    max_lt hb₀.2 (sub_lt_self a (half_pos hε))⟩
  have htNear (t : ℝ) (ht : t ∈ Icc b a) :
      P.c t ∈ e.source ∧ ∀ v : SpaceTimeModel, ChartCausal G V (F t) v → K*‖v‖ ≤ τ v := by
    have hBall' : t ∈ ball a ε := by
      change dist t a < ε
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]
      linarith only [ht.1,le_max_right b₀ (a-ε/2),hε]
    exact hU ⟨hBall hBall',⟨hb.1.le.trans ht.1,ht.2.trans ha.2⟩⟩
  have hMap : MapsTo P.c (Icc b a) e.source := fun t ht => (htNear t ht).1
  refine ⟨b,hb,τ,K,hK,?_,hMap,?_⟩
  · exact (continuousOn_extChartAt j).comp
      (P.continuousOn.mono (Icc_subset_Icc hb.1.le ha.2)) hMap
  intro t ht
  have hn : t ∉ P.joints := hJ t ⟨(le_max_left _ _).trans_lt ht.1,ht.2⟩
  obtain ⟨w,hw,hT⟩ := P.written_future_timelike_jet j t
    ⟨hb.1.trans ht.1,ht.2.trans_le ha.2⟩ hn (htNear t ⟨ht.1.le,ht.2.le⟩).1
  exact ⟨hn,w,hw,(htNear t ⟨ht.1.le,ht.2.le⟩).2 w ⟨hT.1.le,hT.2⟩⟩

end ClassificationInput.OriginalPiecewiseStrictPath
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalPiecewiseStrictPath.cofinal_original_written_chart_clock
