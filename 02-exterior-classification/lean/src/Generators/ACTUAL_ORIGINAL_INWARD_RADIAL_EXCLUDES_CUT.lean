import TOD6_HORIZON_GENERATOR_ACTUAL_FINAL_RADIAL_CUT_EXCLUSION_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_RADIAL_REVERSE_CAUSAL_LINK_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_RADIAL_NULL_EVERYWHERE

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The true central inward arc already determines the forbidden
ray; the terminal normal box is built at its actual endpoint. -/
theorem ClassificationInput.original_inward_radial_arc_excludes_cut
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    {O : Set SpaceTimeModel} (hO : IsOpen O) (ho : O ⊆ (extChartAt STModel p).target)
    (q : ℝ → GeodesicState) {r : ℝ} (hr : 0 < r)
    (hq : TrueGeodesicArc (coordTensor H.g p) O q (Icc 0 r))
    (he : (extChartAt STModel p).symm (q 0).1 ∈ closure (range H.cut.inclusion))
    (heD : (extChartAt STModel p).symm (q 0).1 ∉ H.outside)
    (hN : chartB (coordTensor H.g p) (q 0).1 (q 0).2 (q 0).2 = 0)
    (hO₀ : 0 < chartB (coordTensor H.g p) (q 0).1 (q 0).2
      (writtenTime H.timeDirection p (q 0).1))
    (hOr : 0 < chartB (coordTensor H.g p) (q r).1 (q r).2
      (writtenTime H.timeDirection p (q r).1))
    (x : S) (hY : (q r).1 = extChartAt STModel p (H.cut.inclusion x))
    (hSrc : H.cut.inclusion x ∈ (extChartAt STModel p).source)
    (hXD : H.cut.inclusion x ∈ H.outside) : False := by
  have hqr : (q r).1 ∈ O := (hq r (right_mem_Icc.mpr hr.le)).1
  obtain ⟨A⟩ := actualChartIVP_exists H.g H.g_smooth H.lorentz p O hO ho (q r).1 hqr
  obtain ⟨B⟩ := A.normalBox_exists
  have hG := actualRegularWrittenMetric H.g H.g_smooth H.lorentz p ho
  have hNull : ∀ t ∈ Icc 0 r, chartB (coordTensor H.g p) (q t).1 (q t).2 (q t).2 = 0 :=
    fun t ht => (hq.energy_eq_on_original_interval hG ht (left_mem_Icc.mpr hr.le)).trans hN
  have hC := H.actual_inward_radial_arc_reaches_edge_in_reverse p ho q hr hq hN hO₀
  exact H.actual_final_radial_segment_excludes_same_original_cut p _ he heD ho B q hr hq
    (mem_ball_self B.r_pos) hNull hOr x hY hSrc hXD (fun a ha => hC a ⟨ha.1,ha.2.le⟩)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_inward_radial_arc_excludes_cut