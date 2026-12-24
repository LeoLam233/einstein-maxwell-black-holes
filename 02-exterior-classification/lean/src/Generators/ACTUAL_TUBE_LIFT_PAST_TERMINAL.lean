import TOD6_HORIZON_GENERATOR_BEGIN_ACTUAL_LOCAL_LIFT
import TOD6_HORIZON_GENERATOR_GLUE_LIFTS_CLOSED_DOMAINS_R2

open Set Filter Function Metric
open scoped Topology
namespace EMClassification

theorem horizon_generator_actual_tube_lift_past_terminal
    {Y M : Type*} [TopologicalSpace Y] [TopologicalSpace M]
    (Ψ : Y → M) (e : OpenPartialHomeomorph Y M) (hE : EqOn e Ψ e.source)
    (γ : ℝ → M) (hγ : ContinuousOn γ (Icc (0:ℝ) 1))
    (f : ℝ → Y) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hf : ContinuousOn f (Icc 0 a)) (hMap : EqOn (Ψ ∘ f) γ (Icc 0 a))
    (hq : f a ∈ e.source) :
    ∃ b ∈ Ioc a 1, ∃ F : ℝ → Y,
      ContinuousOn F (Icc 0 b) ∧ EqOn F f (Icc 0 a) ∧
        EqOn (Ψ ∘ F) γ (Icc 0 b) ∧ MapsTo F (Icc a b) e.source := by
  let g := e.symm ∘ γ
  have haI : a ∈ Icc (0:ℝ) 1 := ⟨ha,ha'.le⟩
  have hEq := hMap (right_mem_Icc.mpr ha)
  change Ψ (f a) = γ a at hEq
  have haT : γ a ∈ e.target := by
    rw [←hEq,←hE hq]
    exact e.map_source hq
  have haN : γ ⁻¹' e.target ∈ 𝓝[Icc (0:ℝ) 1] a :=
    (hγ a haI) (e.open_target.mem_nhds haT)
  obtain ⟨δ,hδ,hN⟩ := Metric.mem_nhdsWithin_iff.mp haN
  let b := min (a+δ/2) 1
  have hab : a < b := lt_min (by linarith) ha'
  have hb1 : b ≤ 1 := min_le_right _ _
  have hIn : MapsTo γ (Icc a b) e.target := by
    intro t ht
    apply hN
    refine ⟨?_,ha.trans ht.1,ht.2.trans hb1⟩
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have h := ht.2.trans (min_le_left (a+δ/2) 1)
    linarith only [h,hδ]
  have hg : ContinuousOn g (Icc a b) :=
    e.continuousOn_invFun.comp (hγ.mono (Icc_subset_Icc ha hb1)) hIn
  have hGa : g a = f a := by
    change e.symm (γ a) = f a
    rw [←hEq,←hE hq]
    exact e.left_inv hq
  have hAgree : EqOn f g (Icc 0 a ∩ Icc a b) := by
    intro s hs
    obtain rfl : s = a := le_antisymm hs.1.2 hs.2.1
    exact hGa.symm
  obtain ⟨F,hF,hFa,hFb⟩ := horizon_generator_glue_lifts_closed_domains
    isClosed_Icc isClosed_Icc f g hf hg hAgree
  have hSplit : Icc (0:ℝ) b = Icc 0 a ∪ Icc a b := by
    ext s
    constructor
    · intro hs
      rcases le_total s a with h|h
      · exact Or.inl ⟨hs.1,h⟩
      · exact Or.inr ⟨h,hs.2⟩
    · rintro (h|h)
      · exact ⟨h.1,h.2.trans hab.le⟩
      · exact ⟨ha.trans h.1,h.2⟩
  refine ⟨b,⟨hab,hb1⟩,F,hSplit.symm ▸ hF,hFa,?_,?_⟩
  · intro s hs
    rw [hSplit] at hs
    rcases hs with hs|hs
    · change Ψ (F s) = γ s
      rw [hFa hs]
      exact hMap hs
    · change Ψ (F s) = γ s
      rw [hFb hs]
      change Ψ (e.symm (γ s)) = γ s
      rw [←hE (e.map_target (hIn hs))]
      exact e.right_inv (hIn hs)
  · intro s hs
    rw [hFb hs]
    exact e.map_target (hIn hs)

end EMClassification
#print axioms EMClassification.horizon_generator_actual_tube_lift_past_terminal