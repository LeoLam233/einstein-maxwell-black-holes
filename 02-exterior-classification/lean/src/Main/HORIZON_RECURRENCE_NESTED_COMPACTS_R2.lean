import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

open Set Filter Function
open scoped Topology
namespace EMClassification

/-- The nested compact neighborhoods used for stationary horizon
recurrence produce one actual point and one sequence of positive
returns, rather than a new point for each return. -/
theorem horizon_recurrence_limit {X : Type*} [MetricSpace X]
    (G : X → X) (N : ℕ → ℕ) (Z : Set X) (hZ : IsClosed Z)
    (K : ℕ → Set X) (hmono : Antitone K) (hK0 : IsCompact (K 0))
    (hc : ∀ n, IsClosed (K n)) (hne : ∀ n, (K n ∩ Z).Nonempty)
    (hsmall : ∀ n, ∀ x ∈ K n, ∀ y ∈ K n, dist x y ≤ (1:ℝ)/(n+1))
    (hreturn : ∀ n, MapsTo (G^[N n]) (K (n+1)) (K n)) :
    ∃ x ∈ Z, Tendsto (fun n => (G^[N n]) x) atTop (𝓝 x) := by
  choose x hx using hne
  let Xn : ℕ → K 0 := fun n => ⟨x n,hmono (Nat.zero_le n) (hx n).1⟩
  let _ : CompactSpace (K 0) := isCompact_iff_compactSpace.mp hK0
  obtain ⟨y,σ,hσ,ht⟩ := CompactSpace.tendsto_subseq Xn
  have ht' : Tendsto (fun n => x (σ n)) atTop (𝓝 y.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp ht
  have hyZ : y.val ∈ Z := hZ.mem_of_tendsto ht' (Eventually.of_forall fun n => (hx (σ n)).2)
  have hyK (n : ℕ) : y.val ∈ K n := by
    apply (hc n).mem_of_tendsto ht'
    filter_upwards [hσ.tendsto_atTop.eventually (eventually_ge_atTop n)] with m hm
    exact hmono hm (hx (σ m)).1
  refine ⟨y.val,hyZ,Metric.tendsto_atTop.mpr ?_⟩
  intro ε he
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  refine ⟨m,fun n hn => lt_of_le_of_lt (hsmall n _ (hreturn n (hyK (n+1))) _ (hyK n)) ?_⟩
  have hb : (m:ℝ) ≤ n := by exact_mod_cast hn
  have hlt : 1 < (m:ℝ)*ε := (div_lt_iff₀ he).mp hm
  have hh : 1 < ε * ((n:ℝ)+1) := by nlinarith only [hlt,mul_nonneg he.le (show 0 ≤ (n:ℝ)+1-m by linarith only [hb])]
  rw [div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)]
  exact hh

end EMClassification

#print axioms EMClassification.horizon_recurrence_limit
