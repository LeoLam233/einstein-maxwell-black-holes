import TOD6_HORIZON_ACTUAL_UNIT_NULL_LOCAL_TWO_SIDED_UNIQUENESS

open Set Filter Function Metric
open scoped Topology NNReal
namespace EMClassification
noncomputable section

/-- The no-exit comparison only uses continuity of the original base
and of the phase in a fixed chart. It does not give the bare product
of an ambient point and its implicit tangent coordinates a false
global product topology. -/
theorem horizon_actual_phase_ODE_no_first_chart_exit_by_base_within
    {Y X E : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (π : Y → X) (chart : Y → E) (U : Set X) (hU : IsOpen U)
    (hInj : InjOn chart (π ⁻¹' U)) (V : Set E) (hV : IsOpen V)
    (F : E → E) (K : ℝ≥0) (hF : LipschitzOnWith K F V)
    (c d : ℝ → Y) {a b t : ℝ}
    (hc : ContinuousOn (π ∘ c) (Icc a b)) (hd : ContinuousOn (π ∘ d) (Icc a b))
    (hc' : ∀ s ∈ Icc a b, π (c s) ∈ U → HasDerivAt (chart ∘ c) (F (chart (c s))) s)
    (hd' : ∀ s ∈ Icc a b, π (d s) ∈ U ∧ chart (d s) ∈ V ∧
      HasDerivAt (chart ∘ d) (F (chart (d s))) s)
    (ht : t ∈ Icc a b) (he : c t = d t) :
    EqOn c d (Icc a b) := by
  have hStep (r : ℝ) (hr : r ∈ Icc a b) :
      ∀ᶠ s in 𝓝[Icc a b] r, (c r = d r ↔ c s = d s) := by
    by_cases h : c r = d r
    · have hcS : π (c r) ∈ U := h.symm ▸ (hd' r hr).1
      have hcV : chart (c r) ∈ V := h.symm ▸ (hd' r hr).2.1
      have hCont : ContinuousAt (chart ∘ c) r := (hc' r hr hcS).continuousAt
      have hGood : ∀ᶠ s in 𝓝[Icc a b] r, π (c s) ∈ U ∧ chart (c s) ∈ V :=
        ((hc r hr).eventually (hU.eventually_mem hcS)).and
          (eventually_nhdsWithin_of_eventually_nhds (hCont.eventually (hV.eventually_mem hcV)))
      obtain ⟨Z,hZ,hGood'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hGood
      obtain ⟨ε,hε,hSub⟩ := Metric.mem_nhds_iff.mp hZ
      have hX (s : ℝ) (hs : s ∈ ball r ε) (hs' : s ∈ Icc a b) : π (c s) ∈ U ∧ chart (c s) ∈ V :=
        hGood' ⟨hSub hs,hs'⟩
      have hBall : ball r ε = Ioo (r-ε) (r+ε) := Real.ball_eq_Ioo _ _
      have hr' : r ∈ Ioo (r-ε) (r+ε) := ⟨by linarith,by linarith⟩
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hr')]
        with s hs hs'
      have hlo : min r s ∈ Icc a b := ⟨le_min hr.1 hs.1,(min_le_left r s).trans hr.2⟩
      have hhi : max r s ∈ Icc a b := ⟨hr.1.trans (le_max_left r s),max_le hr.2 hs.2⟩
      have hsub : Icc (min r s) (max r s) ⊆ Icc a b := Icc_subset_Icc hlo.1 hhi.2
      have hgood : Icc (min r s) (max r s) ⊆ Ioo (r-ε) (r+ε) :=
        fun x hx => ⟨(lt_min hr'.1 hs'.1).trans_le hx.1,hx.2.trans_lt (max_lt hr'.2 hs'.2)⟩
      have heq := horizon_actual_null_chart_ODE_agree_from_interior F V K hF (chart ∘ c) (chart ∘ d)
        ⟨min_le_left r s,le_max_left r s⟩
        (fun x hx => ⟨(hX x (hBall.symm ▸ hgood hx) (hsub hx)).2,hc' x (hsub hx) (hX x (hBall.symm ▸ hgood hx) (hsub hx)).1⟩)
        (fun x hx => (hd' x (hsub hx)).2) (congrArg chart h)
      have hsEq : chart (c s) = chart (d s) := heq ⟨min_le_right r s,le_max_right r s⟩
      exact iff_of_true h (hInj (hX s (hBall.symm ▸ hs') hs).1 (hd' s hs).1 hsEq)
    · by_cases hb : π (c r) = π (d r)
      · have hcS : π (c r) ∈ U := hb.symm ▸ (hd' r hr).1
        have hC := (hc' r hr hcS).continuousAt
        have hD := (hd' r hr).2.2.continuousAt
        have he' : chart (c r) ≠ chart (d r) :=
          fun hh => h (hInj hcS (hd' r hr).1 hh)
        obtain ⟨I,J,hI,hJ,hi,hj,hDis⟩ := t2_separation he'
        apply eventually_nhdsWithin_of_eventually_nhds
        filter_upwards [hC.eventually (hI.eventually_mem hi),hD.eventually (hJ.eventually_mem hj)] with s hs hs'
        apply iff_of_false h
        intro hh
        have hJS : chart (c s) ∈ J := by rw [hh]; exact hs'
        exact Set.disjoint_left.mp hDis hs hJS
      · obtain ⟨I,J,hI,hJ,hi,hj,hDis⟩ := t2_separation hb
        filter_upwards [(hc r hr).eventually (hI.eventually_mem hi),
          (hd r hr).eventually (hJ.eventually_mem hj)] with s hs hs'
        apply iff_of_false h
        intro hh
        have hJS : π (c s) ∈ J := by rw [hh]; exact hs'
        exact Set.disjoint_left.mp hDis hs hJS
  intro s hs
  have h := isPreconnected_Icc.induction₂ (fun u v => c u = d u ↔ c v = d v)
    hStep (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) ht hs
  exact h.mp he

end
end EMClassification
#print axioms EMClassification.horizon_actual_phase_ODE_no_first_chart_exit_by_base_within