import TOD6_HORIZON_GENERATOR_ACTUAL_PAST_TRANSVERSE_RAY_EXCLUSION
import TOD6_HORIZON_GENERATOR_ACTUAL_NORMAL_READ_SAME_ARC
import TOD6_HORIZON_GENERATOR_ACTUAL_ORIGINAL_CUT_TRANSVERSE_TANGENT_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_ORIGINAL_CUT_VARIATION_R6

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A true short final part of a past-directed inward ray cannot
arrive at the original cut. Its log/tip and transverse variation are
constructed from the same physical path and the original cut. -/
theorem ClassificationInput.actual_inward_null_arc_cannot_end_on_original_cut
    (H : ClassificationInput (M:=M) (S:=S)) (p edge : M)
    (he : edge ∈ closure (range H.cut.inclusion)) (heD : edge ∉ H.outside)
    {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target)
    {z : SpaceTimeModel} {A : ActualChartIVP (coordTensor H.g p) O z}
    (B : ActualNormalBox A) (q : ℝ → GeodesicState)
    (hq : TrueGeodesicArc (coordTensor H.g p) O q (Icc (0:ℝ) 1))
    (hx : (q 0).1 ∈ ball z B.r) (hy : (q 1).1 ∈ ball z B.r)
    (hSmall : ‖(q 0).2‖ < B.δ)
    (hNull : chartB (coordTensor H.g p) (q 0).1 (q 0).2 (q 0).2 = 0)
    (hOrient : 0 < chartB (coordTensor H.g p) (q 1).1 (q 1).2
        (writtenTime H.timeDirection p (q 1).1))
    (x : S) (hY : (q 1).1 = extChartAt STModel p (H.cut.inclusion x))
    (hSrc : H.cut.inclusion x ∈ (extChartAt STModel p).source)
    (hXD : H.cut.inclusion x ∈ H.outside)
    (hLink : CausalReach H.g H.timeDirection ((extChartAt STModel p).symm (q 0).1) edge) :
    False := by
  let e := extChartAt STModel p
  let G := coordTensor H.g p
  let K := B.tip (q 0).1 (q 1).1
  have hChart := actualChartCone H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction p ho
  obtain ⟨hLog,hTip⟩ := B.reads_same_short_original_arc hChart.spray q hq hx hSmall
  have hWorld : B.world (q 0).1 (q 1).1 = 0 := by
    unfold ActualNormalBox.world
    rwa [hLog]
  have hNil : chartB G (q 1).1 K K = 0 := (B.tip_square hChart.metric hx hy).trans hWorld
  have hOr : 0 < chartB G (q 1).1 K (writtenTime H.timeDirection p (q 1).1) := by
    simpa only [K,hTip] using hOrient
  have hK : K ≠ 0 := by
    intro hk
    rw [hk,map_zero,zero_apply] at hOr
    exact (lt_irrefl (0:ℝ)) hOr
  have hN' := H.actual_cut_null_covector_has_transverse_tangent p x hSrc K hK (by simpa only [← hY] using hNil)
  obtain ⟨v,hv⟩ := hN'
  obtain ⟨c,hc0,hc,hCut⟩ := H.original_cut_written_variation p x hSrc hXD v
  have hc₀ : c 0 = (q 1).1 := hc0.trans hY.symm
  have hC : ContinuousAt (writtenTime H.timeDirection p) (c 0) :=
    (H.direction_continuous p).continuousAt ((isOpen_extChartAt_target p).mem_nhds
      (hc0.symm ▸ e.map_source hSrc))
  exact H.horizon_generator_actual_past_transverse_ray_contradiction p edge he heD ho B
    hx c _ hc (hc₀.symm ▸ hy) (hc₀.symm ▸ hWorld) (by rw [hc0]; dsimp only [K] at hv; rwa [hY] at hv) hC
      (hc₀.symm ▸ hOr) hCut (fun _ ht => ht) hLink

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_inward_null_arc_cannot_end_on_original_cut
