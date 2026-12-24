import TOD6_ACTUAL_HORIZON_GEOMETRIC_GRAPH_BOX_R2
import TOD6_HORIZON_GENERATOR_PHYSICAL_INWARD_DEFINING_DERIVATIVE

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

theorem original_horizon_outside_defining_affine_germ (D : H.ActualHorizonGraphBox p V) :
    ∀ᶠ y : SpaceTimeModel in 𝓝 0,
      (extChartAt STModel p).symm (extChartAt STModel p p + D.L y) ∈ H.outside ↔
        horizonActualGraphDefining D.b y < 0 := by
  let J := fluxBoxFrame 1 (by norm_num)
  have hJ : Tendsto J.symm (𝓝 (0:SpaceTimeModel)) (𝓝 (0 : ℝ × SpaceModel)) := by
    simpa only [map_zero] using (J.symm.continuous.continuousAt (x := (0:SpaceTimeModel))).tendsto
  filter_upwards [hJ.eventually D.outsideGerm] with y hy
  have hRead : J (J.symm y) = y := J.apply_symm_apply y
  have h'' := nullArea_fluxBoxFrame_one_coords (J.symm y).1 (J.symm y).2
  change (J (J.symm y) 0 = (J.symm y).1) ∧
    (nullAreaGraphProjection (J (J.symm y)) = (J.symm y).2) at h''
  rw [hRead] at h''
  change (extChartAt STModel p).symm (extChartAt STModel p p+D.L (J (J.symm y))) ∈ H.outside
    ↔ (J.symm y).1 < D.b (J.symm y).2 at hy
  rw [hRead,← h''.1,← h''.2] at hy
  simpa only [horizonActualGraphDefining,sub_lt_zero] using hy

/-- The true inward null derivative produces the actual signed
side, not a chart-dependent replacement exterior. -/
theorem original_horizon_inward_actual_ray_side_germ
    (D : H.ActualHorizonGraphBox p V) (c : ℝ → SpaceTimeModel) (N : SpaceTimeModel)
    (h₀ : c 0 = 0) (hc : HasDerivAt c N 0)
    (hDiff : DifferentiableAt ℝ (horizonActualGraphDefining D.b) 0)
    (hIn : fderiv ℝ (horizonActualGraphDefining D.b) 0 N < 0) :
    ∀ᶠ r : ℝ in 𝓝 0,
      (extChartAt STModel p).symm (extChartAt STModel p p + D.L (c r)) ∈ H.outside ↔ 0 < r := by
  let f := horizonActualGraphDefining D.b ∘ c
  have hf₀ : f 0 = 0 := by
    simp only [f,Function.comp_apply,h₀,horizonActualGraphDefining,PiLp.zero_apply,map_zero,D.center,sub_zero]
  have hd := hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc h₀.symm
  have hSide := hasDerivAt_iff_tendsto_slope.mp hd
  have hd' : ∀ᶠ r in 𝓝[≠] (0:ℝ), slope f 0 r < 0 := hSide.eventually (Iio_mem_nhds hIn)
  have hSign : ∀ᶠ r in 𝓝 (0:ℝ), f r < 0 ↔ 0 < r := by
    have he : 𝓝[≠] (0:ℝ) ⊔ 𝓝[{0}] (0:ℝ) = 𝓝 0 := by
      rw [← nhdsWithin_union, compl_union_self, nhdsWithin_univ]
    rw [← he]
    refine ⟨?_,?_⟩
    · filter_upwards [hd',self_mem_nhdsWithin] with r hr h
      have hn : r ≠ 0 := h
      rw [slope_def_module,sub_zero,hf₀,sub_zero,smul_eq_mul,← div_eq_inv_mul] at hr
      rcases lt_or_gt_of_ne hn with hm|hm
      · exact iff_of_false (not_lt_of_ge (le_of_lt ((div_neg_iff.mp hr).resolve_right
          (fun h => not_lt_of_ge hm.le h.2)).1)) (not_lt.mpr hm.le)
      · exact iff_of_true ((div_neg_iff.mp hr).resolve_left (fun h => not_lt_of_ge hm.le h.2)).1 hm
    · rw [nhdsWithin_singleton]
      exact
      (Filter.eventually_pure.mpr (show (fun r : ℝ => f r < 0 ↔ 0 < r) 0 from by change f 0 < 0 ↔ 0 < (0:ℝ); rw [hf₀]))
  have hT : Tendsto c (𝓝 0) (𝓝 0) := h₀ ▸ hc.continuousAt.tendsto
  exact (hT.eventually D.original_horizon_outside_defining_affine_germ).and hSign |>.mono
    fun r h => h.1.trans h.2

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.original_horizon_outside_defining_affine_germ
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.original_horizon_inward_actual_ray_side_germ