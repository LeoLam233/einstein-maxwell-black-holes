import TOD6_HORIZON_GENERATOR_ACTUAL_PAST_ARC_EXCLUDES_ORIGINAL_CUT_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_RADIAL_SMALL_INITIAL_SEGMENT_R2

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actual_final_radial_segment_excludes_same_original_cut
    (H : ClassificationInput (M:=M) (S:=S)) (p edge : M)
    (he : edge ∈ closure (range H.cut.inclusion)) (heD : edge ∉ H.outside)
    {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target)
    {z : SpaceTimeModel} {A : ActualChartIVP (coordTensor H.g p) O z}
    (B : ActualNormalBox A) (q : ℝ → GeodesicState) {l r : ℝ} (hlr : l < r)
    (hq : TrueGeodesicArc (coordTensor H.g p) O q (Icc l r))
    (hy : (q r).1 ∈ ball z B.r)
    (hNull : ∀ a ∈ Icc l r, chartB (coordTensor H.g p) (q a).1 (q a).2 (q a).2 = 0)
    (hOrient : 0 < chartB (coordTensor H.g p) (q r).1 (q r).2
        (writtenTime H.timeDirection p (q r).1))
    (x : S) (hY : (q r).1 = extChartAt STModel p (H.cut.inclusion x))
    (hSrc : H.cut.inclusion x ∈ (extChartAt STModel p).source)
    (hXD : H.cut.inclusion x ∈ H.outside)
    (hLink : ∀ a ∈ Ioo l r,
      CausalReach H.g H.timeDirection ((extChartAt STModel p).symm (q a).1) edge) :
    False := by
  have hr : r ∈ Icc l r := right_mem_Icc.mpr hlr.le
  have hsmall := actual_radial_segment_small_initial_velocity q z r B.r B.δ B.δ_pos
    (hq r hr).2.continuousAt hy
  have hpos : ∀ᶠ a : ℝ in 𝓝 r, l < a := Ioi_mem_nhds hlr
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hsmall.and hpos)
  let a := r - ε/2
  have ha : a ∈ ball r ε := by
    rw [mem_ball,Real.dist_eq]
    dsimp [a]
    rw [show r - ε/2 - r = -(ε/2) by ring,abs_neg,abs_of_pos (half_pos hε)]
    linarith
  obtain ⟨⟨hX,hV⟩,hL⟩ := hBall ha
  have har : a < r := by dsimp [a]; linarith
  let c := fun t => geodesicStateScale (r-a) (q (a+(r-a)*t))
  have hMap : MapsTo (fun t : ℝ => a+(r-a)*t) (Icc 0 1) (Icc l r) := by
    intro t ht
    have h₁ := mul_nonneg (sub_nonneg.mpr har.le) ht.1
    have h₂ := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr har.le)
    simp only [mul_one] at h₂
    exact ⟨by linarith,by linarith⟩
  have hc : TrueGeodesicArc (coordTensor H.g p) O c (Icc 0 1) :=
    trueGeodesicArc_affine_segment _ O q _ _ a (r-a) hq hMap
  have hc0 : c 0 = geodesicStateScale (r-a) (q a) := by simp only [c,mul_zero,add_zero]
  have hc1 : c 1 = geodesicStateScale (r-a) (q r) := by
    simp only [c,mul_one,show a+(r-a)=r by ring]
  have hNullc : chartB (coordTensor H.g p) (c 0).1 (c 0).2 (c 0).2 = 0 := by
    rw [hc0]
    let B₀ := chartB (coordTensor H.g p) (q a).1
    change B₀ ((r-a) • (q a).2) ((r-a) • (q a).2) = 0
    rw [map_smul B₀,smul_apply,map_smul (B₀ (q a).2),smul_eq_mul,smul_eq_mul]
    change (r-a)*((r-a)*chartB (coordTensor H.g p) (q a).1 (q a).2 (q a).2) = 0
    rw [hNull a ⟨hL.le,har.le⟩,mul_zero,mul_zero]
  have hOrc : 0 < chartB (coordTensor H.g p) (c 1).1 (c 1).2
      (writtenTime H.timeDirection p (c 1).1) := by
    rw [hc1,geodesicStateScale_apply,map_smul,smul_apply,smul_eq_mul]
    exact mul_pos (sub_pos.mpr har) hOrient
  exact H.actual_inward_null_arc_cannot_end_on_original_cut p edge he heD ho B c hc
    (by simpa only [hc0,geodesicStateScale_apply] using hX)
    (by simpa only [hc1,geodesicStateScale_apply] using hy) (hc0.symm ▸ hV) hNullc hOrc x
    (by simpa only [hc1,geodesicStateScale_apply] using hY) hSrc hXD
    (by simpa only [hc0,geodesicStateScale_apply] using hLink a ⟨hL,har⟩)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_final_radial_segment_excludes_same_original_cut