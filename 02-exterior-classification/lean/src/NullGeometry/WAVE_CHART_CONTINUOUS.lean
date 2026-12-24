import NULL_AREA_WAVE_ISOMETRY
import NULL_AREA_GRADIENT_CONTDIFF_R2
import NULL_AREA_AC_SMOOTH_FACTORS_R2

open Set Filter Function
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

/-- Continuity of the actual wave written in any regular smooth
metric chart. The weighted first derivative expression agrees on
the entire open regular region, so no chart-global metric is used. -/
theorem nullArea_chartWave_continuousAt (G : Cov2) (φ : SpaceTimeModel → ℝ)
    {O : Set SpaceTimeModel} (hO : IsOpen O) {x : SpaceTimeModel} (hx : x ∈ O)
    (hG : ∀ z ∈ O, ∀ i j, ContDiffAt ℝ 1 (fun y => G y i j) z)
    (hφ : ∀ z ∈ O, ContDiffAt ℝ (1+1) φ z)
    (hd : ∀ z ∈ O, (G z).det < 0)
    (hs : ∀ z ∈ O, (G z).transpose = G z) :
    ContinuousAt (nullAreaChartWave G φ) x := by
  let V := chartGradient G φ
  let ρ := chartVolumeDensity G
  have hV (z : SpaceTimeModel) (hz : z ∈ O) : ContDiffAt ℝ 1 V z :=
    nullArea_chartGradient_contDiffAt G (hG z hz) (hd z hz).ne (hφ z hz)
  have hρ (z : SpaceTimeModel) (hz : z ∈ O) : ContDiffAt ℝ 1 ρ z :=
    nullArea_volumeFactor_contDiffAt G (hd z hz) (hG z hz)
  have hW (i : Ix4) (z : SpaceTimeModel) (hz : z ∈ O) :
      ContDiffAt ℝ 1 (fun y => ρ y * V y i) z :=
    (hρ z hz).mul ((axisRead i).contDiff.contDiffAt.comp z (hV z hz))
  have hc : ContinuousAt (chartWeightedDivergence ρ V) x := by
    unfold chartWeightedDivergence chartPartial
    let a := fun (i : Ix4) (z : SpaceTimeModel) =>
      fderiv ℝ (fun y => ρ y * V y i) z (eAxis i)
    have ha (i : Ix4) : ContinuousAt (a i) x := by
      have he : ContDiffAt ℝ (0+1) (fun y => ρ y * V y i) x := by
        simpa only [zero_add] using hW i x hx
      exact he.fderiv_right_succ.continuousAt.clm_apply continuousAt_const
    have HS (Z : Finset Ix4) : ContinuousAt (fun z => ∑ i ∈ Z, a i z) x := by
      induction Z using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuousAt_const
      | @insert i Z hi ih =>
        simp only [Finset.sum_insert hi]
        exact (ha i).add ih
    exact HS Finset.univ
  have hPos (z : SpaceTimeModel) (hz : z ∈ O) : 0 < ρ z :=
    Real.sqrt_pos.mpr (abs_pos.mpr (hd z hz).ne)
  have hv := hc.div (hρ x hx).continuousAt (hPos x hx).ne'
  apply hv.congr_of_eventuallyEq
  filter_upwards [hO.eventually_mem hx] with z hz
  have hjet : MetricJetAt G z :=
    fun i j => (hG z hz i j).differentiableAt (by decide)
  have hw := chartVolume_weighted_actual G V z hjet (hs z hz) (hd z hz)
    (fun i => ((axisRead i).differentiableAt.comp z ((hV z hz).differentiableAt (by decide))))
  change nullAreaChartWave G φ z = chartWeightedDivergence ρ V z / ρ z
  rw [hw,mul_comm]
  exact (mul_div_cancel_right₀ _ (hPos z hz).ne').symm

end
end EMClassification
#print axioms EMClassification.nullArea_chartWave_continuousAt
