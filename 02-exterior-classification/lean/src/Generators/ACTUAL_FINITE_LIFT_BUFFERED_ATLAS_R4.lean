import TOD6_HORIZON_GENERATOR_ACTUAL_TERMINAL_RECHART_INVERSE_GERMS_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_TERMINAL_LOWER_FROM_BUFFERED_FAMILY_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_FINITE_LIFT_ONLY_TERMINAL_CHART_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S B : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B] [FiniteDimensional ℝ B]
local notation "Q" => (ℝ × (B × ℝ))

/-- Finish the original cofinal lift bound from actual buffered
physical charts: no quantitative bound in the arbitrary terminal
chart is requested. The chart is chosen from the true path endpoint. -/
theorem ClassificationInput.original_finite_lift_cofinal_from_buffered_physical_atlas
    (H : ClassificationInput (M:=M) (S:=S))
    (Ψ : Q → M) (rb rr : ℝ) (hDim : Module.finrank ℝ Q = Module.finrank ℝ SpaceTimeModel)
    {p q : H.outside} (P : H.OriginalPiecewiseStrictPath p q) {a : ℝ}
    (f : ℝ → horizonGeneratorPositiveTube B rb rr) (ha : a ∈ Ioc (0:ℝ) 1)
    (hf : ContinuousOn f (Ico 0 a))
    (he : EqOn (Ψ ∘ Subtype.val ∘ f) P.c (Ico 0 a))
    {ι : Type*} [Fintype ι] (j : ι → M) (K : ι → Set M)
    (hK : ∀ i, IsClosed (K i))
    (hBuf : ∀ i, K i ⊆ (extChartAt STModel (j i)).source)
    (hΨ : ∀ y ∈ horizonGeneratorPositiveTube B rb rr, ContinuousAt Ψ y)
    (hSmooth : ∀ p y, Ψ y ∈ (extChartAt STModel p).source →
      y ∈ horizonGeneratorPositiveTube B rb rr →
      ContDiffAt ℝ (1+1) ((extChartAt STModel p) ∘ Ψ) y)
    (c : ℝ) (hc : 0 < c)
    (hLocal : ∀ y ∈ horizonGeneratorPositiveTube B rb rr, ∃ i, Ψ y ∈ K i ∧
      ∀ v : Q, c*‖v‖ ≤ ‖fderiv ℝ ((extChartAt STModel (j i)) ∘ Ψ) y v‖) :
    ∃ L : Ico (0:ℝ) a → ℝ, ∃ L₀ A : ℝ, 0 ≤ A ∧
      (let l : Filter (Ico (0:ℝ) a) := comap Subtype.val (𝓝[Ico (0:ℝ) a] a)
       Tendsto L l (𝓝 L₀) ∧
       ∃ J ∈ l, ∀ s ∈ J, ∀ s' ∈ J, dist (f s.val).val (f s'.val).val ≤ A*|L s-L s'|) := by
  let k := P.c a
  let e := extChartAt STModel k
  let l := 𝓝[Ico (0:ℝ) a] a
  let u := Subtype.val ∘ f
  let Z := e ∘ Ψ
  have hPc : ContinuousWithinAt P.c (Icc (0:ℝ) 1) a :=
    P.continuousOn a ⟨ha.1.le,ha.2⟩
  have hP : Tendsto P.c l (𝓝 k) :=
    (hPc.mono (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ha.2))).tendsto
  have hk : k ∈ e.source := mem_extChartAt_source k
  have hOverlap : ∀ᶠ t in l, P.c t ∈ e.source :=
    hP.eventually ((isOpen_extChartAt_source k).eventually_mem hk)
  have hZ : Tendsto (Z ∘ u) l (𝓝 (e k)) := by
    have hEq : (Z ∘ u) =ᶠ[l] e ∘ P.c :=
      Filter.Eventually.mono (show ∀ᶠ t in l, t ∈ Ico (0:ℝ) a from self_mem_nhdsWithin)
        (fun t ht => congrArg e (he ht))
    exact (((continuousOn_extChartAt k).continuousAt
      ((isOpen_extChartAt_source k).mem_nhds hk)).tendsto.comp hP).congr' hEq.symm
  have hBC (i : ι) (hi : k ∈ K i) : ContinuousAt (fderiv ℝ (H.rechart k (j i))) (e k) :=
    H.original_rechart_inverse_derivative_continuous_at_overlap (j i) k k hk (hBuf i hi)
  have hPack : ∀ᶠ t in l, ∃ i, P.c t ∈ K i ∧
      DifferentiableAt ℝ Z (u t) ∧ DifferentiableAt ℝ (H.rechart k (j i)) (Z (u t)) ∧
      (((extChartAt STModel (j i)) ∘ Ψ) =ᶠ[𝓝 (u t)] H.rechart k (j i) ∘ Z) ∧
      ∀ v, c*‖v‖ ≤ ‖fderiv ℝ ((extChartAt STModel (j i)) ∘ Ψ) (u t) v‖ := by
    filter_upwards [self_mem_nhdsWithin,hOverlap] with t ht hp
    have hy : u t ∈ horizonGeneratorPositiveTube B rb rr := (f t).property
    have hEq : Ψ (u t) = P.c t := he ht
    obtain ⟨i,hi,hL⟩ := hLocal (u t) hy
    have hSrc : Ψ (u t) ∈ e.source := hEq.symm ▸ hp
    exact ⟨i,hEq ▸ hi,(hSmooth k (u t) hSrc hy).differentiableAt (by norm_num),
      (H.rechart_iso hSrc (hBuf i hi)).smooth.differentiableAt (by norm_num),
      H.original_tube_rechart_composes_at_overlap Ψ (u t) (j i) k (hΨ _ hy) hSrc,hL⟩
  obtain ⟨d,hd,hL⟩ := horizon_tube_terminal_chart_lower_from_buffered_family K hK P.c k hP
    u (fun i => (extChartAt STModel (j i)) ∘ Ψ) Z (e k) hZ (fun i => H.rechart k (j i))
    hBC c hc hPack
  apply H.original_finite_lift_cofinal_budget_from_terminal_chart_only Ψ rb rr hDim P f ha hf he
  have hE : ∀ᶠ t in l, (∀ v, d*‖v‖ ≤ ‖fderiv ℝ Z (u t) v‖) ∧ P.c t ∈ e.source := hL.and hOverlap
  obtain ⟨U,hU,hSub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hE
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp hU
  let b := max (a/2) (a-ε/2)
  have hb : b ∈ Ioo (0:ℝ) a := ⟨(half_pos ha.1).trans_le (le_max_left _ _),
    max_lt (half_lt_self ha.1) (by linarith)⟩
  refine ⟨b,hb,d,hd,?_⟩
  intro t ht
  have htI : t ∈ Ico 0 a := ⟨(hb.1.trans ht.1).le,ht.2⟩
  have htU : t ∈ U := hεU (by
    rw [mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)]
    have Ht := (le_max_right (a/2) (a-ε/2)).trans_lt ht.1
    linarith)
  obtain ⟨htB,htS⟩ := hSub (show t ∈ U ∩ Ico 0 a from ⟨htU,htI⟩)
  have hEq : Ψ (u t) = P.c t := he htI
  have hSrc : Ψ (u t) ∈ (extChartAt STModel k).source := by rw [hEq]; exact htS
  exact ⟨hSmooth k (u t) hSrc (f t).property,htB⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_finite_lift_cofinal_from_buffered_physical_atlas