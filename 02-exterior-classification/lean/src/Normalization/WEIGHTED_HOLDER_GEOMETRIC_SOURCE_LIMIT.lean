import TOD4_SCHAUDER_ACTUAL_HOLDER_MATRIX_GEOMETRIC_LIMIT_R2

/-! Exact weighted source-class completion for the physical rest
harmonic chart. Both weights may vary spatially and the limit
keeps the same local Hölder exponent, unlike a local-only limit. -/
namespace EMClassification
open Set Filter Metric
open scoped Topology
noncomputable section
set_option autoImplicit false

def normWeightedHolderSource {X:Type*} (w:X→ℝ) (m:X→X→ℝ)
    (A:ℝ) (f:X→ℝ) : Prop :=
  (∀x,|f x|≤A*w x) ∧ ∀x y,|f x-f y|≤A*m x y

theorem norm_weighted_holder_source_geometric_limit {X:Type*}
    (w:X→ℝ) (m:X→X→ℝ) (hw:∀x,0≤w x) (hm:∀x y,0≤m x y)
    (P:ℕ→X→ℝ) (D q:ℝ) (D0:0≤D) (q0:0≤q) (q1:q<1)
    (step:∀n,normWeightedHolderSource w m (D*q^n) (P (n+1)-P n)) :
    ∃F:X→ℝ,(∀x,Tendsto (fun n=>P n x) atTop (𝓝 (F x))) ∧
      ∀n,normWeightedHolderSource w m (D*q^n/(1-q)) (F-P n) := by
  have Q : 0<1-q := by linarith only [q1]
  let A := fun n=>D*q^n/(1-q)
  have a0 (n:ℕ) : 0≤A n := div_nonneg (by positivity) Q.le
  have A0 : Tendsto A atTop (𝓝 0) := by
    simpa only [A,mul_zero,zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).const_mul D).div_const (1-q)
  have chain (n k:ℕ) : normWeightedHolderSource w m
      (A n-A (n+k)) (P (n+k)-P n) := by
    induction k with
    | zero => simp [normWeightedHolderSource]
    | succ k ih =>
      have E : A n-A (n+k)+D*q^(n+k)=A n-A (n+k+1) := by
        dsimp only [A]
        rw [pow_succ q (n+k)]
        field_simp [Q.ne']
        ring
      obtain ⟨hx,hxy⟩ := step (n+k)
      constructor
      · intro x
        simp only [Nat.add_succ,Pi.sub_apply] at hx ⊢
        rw [show P (n+k+1) x-P n x=
          (P (n+k) x-P n x)+(P (n+k+1) x-P (n+k) x) by ring]
        exact ((abs_add_le _ _).trans (add_le_add (ih.1 x) (hx x))).trans_eq (by rw [←add_mul,E])
      · intro x y
        simp only [Nat.add_succ,Pi.sub_apply] at hxy ⊢
        rw [show (P (n+k+1) x-P n x)-(P (n+k+1) y-P n y)=
          ((P (n+k) x-P n x)-(P (n+k) y-P n y))+
          ((P (n+k+1) x-P (n+k) x)-(P (n+k+1) y-P (n+k) y)) by ring]
        exact ((abs_add_le _ _).trans (add_le_add (ih.2 x y) (hxy x y))).trans_eq
          (by rw [←add_mul,E])
  have uni (n k:ℕ) (h:n≤k) : normWeightedHolderSource w m (A n) (P k-P n) := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    have E : A n-A (n+r)≤A n := sub_le_self _ (a0 _)
    exact ⟨fun x=>(chain n r).1 x |>.trans (mul_le_mul_of_nonneg_right E (hw x)),
      fun x y=>(chain n r).2 x y |>.trans (mul_le_mul_of_nonneg_right E (hm x y))⟩
  have cu (x:X) : CauchySeq (fun n=>P n x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε e
    have d : Tendsto (fun n=>A n*w x) atTop (𝓝 0) := by
      simpa only [zero_mul] using A0.mul_const (w x)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (d (Iio_mem_nhds e))
    refine ⟨N,?_⟩
    intro a ha b hb
    rw [Real.dist_eq]
    rcases le_total a b with h|h
    · rw [abs_sub_comm]
      exact ((uni a b h).1 x).trans_lt (hN a ha)
    · exact ((uni b a h).1 x).trans_lt (hN b hb)
  choose F lim using fun x=>cauchySeq_tendsto_of_complete (cu x)
  refine ⟨F,lim,?_⟩
  intro n
  constructor
  · intro x
    exact le_of_tendsto (((lim x).sub tendsto_const_nhds).abs)
      ((eventually_ge_atTop n).mono fun k hk=>(uni n k hk).1 x)
  · intro x y
    have X₀ : Tendsto (fun _ : ℕ=>P n x) atTop (𝓝 (P n x)) := tendsto_const_nhds
    have Y₀ : Tendsto (fun _ : ℕ=>P n y) atTop (𝓝 (P n y)) := tendsto_const_nhds
    exact le_of_tendsto ((((lim x).sub X₀).sub ((lim y).sub Y₀)).abs)
      ((eventually_ge_atTop n).mono fun k hk=>(uni n k hk).2 x y)

end
end EMClassification
#print axioms EMClassification.norm_weighted_holder_source_geometric_limit
