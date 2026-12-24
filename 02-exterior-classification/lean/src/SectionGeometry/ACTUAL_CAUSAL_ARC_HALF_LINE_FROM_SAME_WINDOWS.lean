import TOD4_S1_ACTUAL_CAUSAL_ARCS_COUNTABLE_WINDOWS_DIAGONAL

open Set Filter Function Metric TopologicalSpace
open scoped Topology BoundedContinuousFunction
namespace EMClassification.Tod4
noncomputable section

/-- Glue the countably many compatible uniform limits to one actual
half-line. The growing-window paths are restrictions of the same
original arcs, not separately chosen worlds. Every nested closed
constraint holding eventually passes to this very same path. -/
theorem actualS1_actual_same_window_limits_glue_one_half_line
    {Y : Type*} [MetricSpace Y] (K₀ : Set Y) (Kc : IsCompact K₀)
    (γ : ℕ→ℝ→Y)
    (w : ℕ→∀ j : ℕ,Set.Icc (0:ℝ) (j:ℝ)→ᵇY)
    (C : NNReal) (L : ∀ n j,LipschitzWith C (w n j))
    (same : ∀ n j t,w n j t=γ n t.val)
    (inside : ∀ n j t,w n j t∈K₀)
    (K : ℕ→Set Y) (Kclosed : ∀ k,IsClosed (K k))
    (eventual : ∀ k j,∀ᶠ n in atTop,∀ t,w n j t∈K k) :
    ∃ b : Set.Ici (0:ℝ)→Y,∃ φ : ℕ→ℕ,StrictMono φ ∧
      LipschitzWith C b ∧ (∀ t,b t∈K₀∩⋂ k,K k) ∧
      ∀ j : ℕ, ∃ v : Set.Icc (0:ℝ) (j:ℝ)→ᵇY,
        Tendsto (fun n=>w (φ n) j) atTop (𝓝 v) ∧
        ∀ t,v t=b ⟨t.val,t.property.1⟩ := by
  obtain ⟨v,φ,inc,T⟩ := actualS1_actual_countable_windows_common_uniform_subsequence
    (fun j=>Set.Icc (0:ℝ) (j:ℝ)) K₀ Kc w (fun _=>C) L inside
  have point (j : ℕ) (t : Set.Icc (0:ℝ) (j:ℝ)) :
      Tendsto (fun n=>γ (φ n) t.val) atTop (𝓝 (v j t)) := by
    have P := ((BoundedContinuousFunction.lipschitz_eval_const t).continuous.tendsto (v j)).comp (T j).1
    exact P.congr (fun n=>same (φ n) j t)
  have coh (j k : ℕ) (t : ℝ) (J : t∈Icc (0:ℝ) (j:ℝ)) (K' : t∈Icc (0:ℝ) (k:ℝ)) :
      v j ⟨t,J⟩=v k ⟨t,K'⟩ := tendsto_nhds_unique (point j ⟨t,J⟩) (point k ⟨t,K'⟩)
  have idx (t : Set.Ici (0:ℝ)) : ∃ n : ℕ,t.val≤(n:ℝ) := exists_nat_ge t.val
  let b : Set.Ici (0:ℝ)→Y := fun t=>v (idx t).choose ⟨t.val,t.property,(idx t).choose_spec⟩
  have read (j : ℕ) (t : Set.Icc (0:ℝ) (j:ℝ)) : v j t=b ⟨t.val,t.property.1⟩ :=
    coh j (idx ⟨t.val,t.property.1⟩).choose t.val t.property ⟨t.property.1,(idx ⟨t.val,t.property.1⟩).choose_spec⟩
  refine ⟨b,φ,inc,?_,?_,fun j=>⟨v j,(T j).1,read j⟩⟩
  · apply LipschitzWith.of_dist_le_mul
    intro s t
    obtain ⟨j,J⟩ := exists_nat_ge (max s.val t.val)
    let S : Set.Icc (0:ℝ) (j:ℝ) := ⟨s.val,s.property,(le_max_left _ _).trans J⟩
    let T' : Set.Icc (0:ℝ) (j:ℝ) := ⟨t.val,t.property,(le_max_right _ _).trans J⟩
    change dist (b ⟨S.val,S.property.1⟩) (b ⟨T'.val,T'.property.1⟩)≤(C:ℝ)*dist S T'
    rw [←read j S,←read j T']
    exact (T j).2.2.dist_le_mul S T'
  · intro t
    let j := (idx t).choose
    let T' : Set.Icc (0:ℝ) (j:ℝ) := ⟨t.val,t.property,(idx t).choose_spec⟩
    change v j T'∈K₀∩⋂ k,K k
    refine ⟨(T j).2.1 T',mem_iInter.mpr ?_⟩
    intro k
    have ev := inc.tendsto_atTop.eventually (eventual k j)
    have h : ∀ᶠ n in atTop,γ (φ n) t.val∈K k := by
      filter_upwards [ev] with n N
      exact (same (φ n) j T') ▸ N T'
    exact (Kclosed k).mem_of_tendsto (point j T') h

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_actual_same_window_limits_glue_one_half_line
