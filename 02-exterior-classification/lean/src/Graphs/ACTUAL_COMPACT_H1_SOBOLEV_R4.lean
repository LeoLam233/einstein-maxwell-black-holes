import TOD4_GRAPH_WEAK_SOBOLEV_FINITE_VOLUME_R3
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The C30R 2→6 inequality for the true compactly supported weak
test after completion. The cut-off and its actual derivative
are extended by zero in the same physical chart, so neither
the Sobolev cost nor the L² limit acquires a second density. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ENNReal ContDiff
noncomputable section
local instance : Fact (1 ≤ (6:ℝ≥0∞)) := ⟨by norm_num⟩

theorem graphELpNorm_same_support_measure
    {Y F : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [NormedAddCommGroup F] (ν : Measure Y) (O : Set Y) (hO : MeasurableSet O)
    (u : Y→F) (hU : tsupport u⊆O) (p : ℝ≥0∞) :
    eLpNorm u p ν=eLpNorm u p (ν.restrict O) := by
  have hh : O.indicator u=u := by
    funext y
    by_cases hy : y∈O
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy,image_eq_zero_of_notMem_tsupport (fun h=>hy (hU h))]
  rw [←eLpNorm_indicator_eq_eLpNorm_restrict hO,hh]

theorem graphSmoothSobolev_same_box
    (O : Set SpaceModel) (hO : MeasurableSet O)
    (C : NNReal)
    (Sob : ∀ u : SpaceModel→ℝ,ContDiff ℝ 1 u→HasCompactSupport u →
      eLpNorm u 6 volume ≤ (C:ℝ≥0∞)*eLpNorm (fderiv ℝ u) 2 volume)
    (u : SpaceModel→ℝ) (hC : ContDiff ℝ 1 u) (hK : HasCompactSupport u) (hU : tsupport u⊆O)
    (v : Lp ℝ 6 (volume.restrict O))
    (g : Lp (SpaceModel→L[ℝ] ℝ) 2 (volume.restrict O))
    (hv : (v : SpaceModel→ℝ)=ᵐ[volume.restrict O] u)
    (hg : (g : SpaceModel→SpaceModel→L[ℝ] ℝ)=ᵐ[volume.restrict O] fderiv ℝ u) :
    ‖v‖≤C*‖g‖ := by
  have hD : tsupport (fderiv ℝ u)⊆O := (tsupport_fderiv_subset ℝ).trans hU
  have h := Sob u hC hK
  rw [graphELpNorm_same_support_measure volume O hO u hU 6,
    graphELpNorm_same_support_measure volume O hO (fderiv ℝ u) hD 2,
    ←eLpNorm_congr_ae hv,←eLpNorm_congr_ae hg] at h
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (Lp.eLpNorm_ne_top g)) h
  rwa [ENNReal.toReal_mul,ENNReal.coe_toReal,←Lp.norm_def,←Lp.norm_def] at hh

theorem actualCompactGraphH1_to_L6_same_measure
    (O : Set SpaceModel) (hO : MeasurableSet O)
    (U : ℕ→SpaceModel→ℝ)
    [IsFiniteMeasure ((volume : Measure SpaceModel).restrict O)]
    (hS : ∀ n,ContDiff ℝ 1 (U n))
    (hK : ∀ n,HasCompactSupport (U n)) (hOall : ∀ n,tsupport (U n)⊆O)
    (u₂ : ℕ→Lp ℝ 2 (volume.restrict O))
    (d : ℕ→Lp (SpaceModel→L[ℝ] ℝ) 2 (volume.restrict O))
    (u : Lp ℝ 2 (volume.restrict O))
    (g : Lp (SpaceModel→L[ℝ] ℝ) 2 (volume.restrict O))
    (hUcoef : ∀ n,(u₂ n : SpaceModel→ℝ)=ᵐ[volume.restrict O] U n)
    (hDcoef : ∀ n,(d n : SpaceModel→SpaceModel→L[ℝ] ℝ)=ᵐ[volume.restrict O] fderiv ℝ (U n))
    (hu : Tendsto u₂ atTop (𝓝 u)) (hg : Tendsto d atTop (𝓝 g)) :
    ∃ C : NNReal,∃ v : Lp ℝ 6 (volume.restrict O),
      (v : SpaceModel→ℝ)=ᵐ[volume.restrict O] u ∧ ‖v‖≤C*‖g‖ := by
  obtain ⟨C,Sob⟩ := horizon_sobolev_three_smooth
  let μ : Measure SpaceModel := volume.restrict O
  have hm (n : ℕ) : MemLp (U n) 6 μ :=
    ((hS n).continuous.memLp_of_hasCompactSupport (hK n) (μ:=volume) (p:=6)).restrict O
  let u₆ := fun n => (hm n).toLp (U n)
  have hV (n : ℕ) : (u₆ n : SpaceModel→ℝ)=ᵐ[μ] U n := MemLp.coeFn_toLp (hm n)
  have hSame : (fun n => actualFiniteL6_toL2 μ (u₆ n))=u₂ := by
    funext n
    apply Lp.ext
    exact (actualFiniteL6_toL2_ae μ (u₆ n)).trans ((hV n).trans (hUcoef n).symm)
  have h₁ (n : ℕ) : ‖u₆ n‖≤C*‖d n‖ :=
    graphSmoothSobolev_same_box O hO C Sob (U n) (hS n) (hK n) (hOall n) (u₆ n) (d n) (hV n) (hDcoef n)
  have h₂ (m n : ℕ) : ‖u₆ m-u₆ n‖≤C*‖d m-d n‖ := by
    have hUC : ContDiff ℝ 1 (U m-U n) := (hS m).sub (hS n)
    have hUK : HasCompactSupport (U m-U n) := (hK m).sub (hK n)
    have hUO : tsupport (U m-U n)⊆O :=
      (tsupport_sub (U m) (U n)).trans (union_subset (hOall m) (hOall n))
    have hV' : ((u₆ m-u₆ n : Lp ℝ 6 μ) : SpaceModel→ℝ)=ᵐ[μ] U m-U n := by
      filter_upwards [Lp.coeFn_sub (u₆ m) (u₆ n),hV m,hV n] with x hx hm hn
      exact hx.trans (congrArg₂ Sub.sub hm hn)
    have hD' : ((d m-d n : Lp (SpaceModel→L[ℝ] ℝ) 2 μ) : SpaceModel→SpaceModel→L[ℝ] ℝ)
        =ᵐ[μ] fderiv ℝ (U m-U n) := by
      filter_upwards [Lp.coeFn_sub (d m) (d n),hDcoef m,hDcoef n] with x hx hm hn
      have hd₀ := ((hS m).differentiable (by decide) x).hasFDerivAt
      have hd₁ := ((hS n).differentiable (by decide) x).hasFDerivAt
      exact (hx.trans (congrArg₂ Sub.sub hm hn)).trans (hd₀.sub hd₁).fderiv.symm
    exact graphSmoothSobolev_same_box O hO C Sob (U m-U n) hUC hUK hUO (u₆ m-u₆ n) (d m-d n) hV' hD'
  exact ⟨C,actualGraphSobolev_extend_by_same_L2_limit μ u₆ d u g C C.2
    (hSame.symm ▸ hu) hg h₁ h₂⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphELpNorm_same_support_measure
#print axioms EMClassification.Tod4.graphSmoothSobolev_same_box
#print axioms EMClassification.Tod4.actualCompactGraphH1_to_L6_same_measure