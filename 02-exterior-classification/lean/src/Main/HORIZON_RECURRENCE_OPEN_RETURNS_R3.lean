import HORIZON_RECURRENCE_NESTED_COMPACTS_R2

open Set Filter Function
open scoped Topology
namespace EMClassification

/-- Recurrent actual point from arbitrarily late returns in every open
set meeting the invariant distribution support. The only geometric
input here is the local compact shrinking operation for open charts. -/
theorem horizon_recurrent_of_open_returns {X : Type*} [MetricSpace X]
    (G : X → X) (hG : Continuous G) (Z : Set X) (hZ : IsClosed Z) (hZne : Z.Nonempty)
    (hshrink : ∀ (U : Set X), IsOpen U → ∀ x ∈ U, ∀ ε > 0,
      ∃ V, IsOpen V ∧ x ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
        ∀ a ∈ closure V, ∀ b ∈ closure V, dist a b ≤ ε)
    (hreturn : ∀ U, IsOpen U → (U ∩ Z).Nonempty → ∀ n : ℕ,
      ∃ m > n, ∃ x ∈ U ∩ Z, (G^[m]) x ∈ U) :
    ∃ x ∈ Z, ∃ N : ℕ → ℕ, (∀ n, n < N n) ∧
       Tendsto (fun n => (G^[N n]) x) atTop (𝓝 x) := by
  classical
  let Good := fun V : Set X => IsOpen V ∧ (V ∩ Z).Nonempty ∧ IsCompact (closure V)
  let Next := fun (n : ℕ) (V W : Set X) (m : ℕ) =>
    closure W ⊆ V ∧ MapsTo (G^[m]) (closure W) V ∧
      ∀ a ∈ closure W, ∀ b ∈ closure W, dist a b ≤ (1:ℝ)/(n+2)
  obtain ⟨x,hx⟩ := hZne
  obtain ⟨V₀,ho,hx₀,hcomp,_,hdiam⟩ :=
    hshrink univ isOpen_univ x (mem_univ _) 1 zero_lt_one
  let a₀ : {V // Good V} := ⟨V₀,ho,⟨x,hx₀,hx⟩,hcomp⟩
  have step (n : ℕ) (V : {V // Good V}) :
      ∃ m > n, ∃ W : {V // Good V}, Next n V.val W.val m := by
    obtain ⟨m,hm,z,hz,hGz⟩ := hreturn _ V.property.1 V.property.2.1 n
    let U := V.val ∩ (G^[m]) ⁻¹' V.val
    have hU : IsOpen U := V.property.1.inter (V.property.1.preimage (hG.iterate m))
    obtain ⟨W,hW,hzW,hCW,hWV,hdiam'⟩ :=
      hshrink U hU z ⟨hz.1,hGz⟩ ((1:ℝ)/(n+2)) (by positivity)
    exact ⟨m,hm,⟨W,hW,⟨z,hzW,hz.2⟩,hCW⟩,
      fun _ ha => (hWV ha).1,fun _ ha => (hWV ha).2,hdiam'⟩
  choose Nstep hNstep Wstep hWstep using step
  let V : ℕ → {V // Good V} := Nat.rec a₀ Wstep
  let N := fun n => Nstep n (V n)
  let K := fun n => closure (V n).val
  have hkstep (n : ℕ) : K (n+1) ⊆ K n :=
    fun _ hx => subset_closure ((hWstep n (V n)).1 hx)
  have hKm : Antitone K := antitone_nat_of_succ_le hkstep
  have hK0 : IsCompact (K 0) := a₀.property.2.2
  have hKn (n : ℕ) : (K n ∩ Z).Nonempty :=
    (V n).property.2.1.mono (fun _ hx => ⟨subset_closure hx.1,hx.2⟩)
  have hKd (n : ℕ) : ∀ a ∈ K n, ∀ b ∈ K n, dist a b ≤ (1:ℝ)/(n+1) := by
    cases n with
    | zero => simpa [K,V,a₀] using hdiam
    | succ n =>
      have hd := (hWstep n (V n)).2.2
      simpa only [Nat.cast_succ,add_assoc,one_add_one_eq_two] using hd
  have hKr (n : ℕ) : MapsTo (G^[N n]) (K (n+1)) (K n) :=
    fun _ hx => subset_closure ((hWstep n (V n)).2.1 hx)
  obtain ⟨z,hz,hlim⟩ := horizon_recurrence_limit G N Z hZ K hKm hK0 (fun _ => isClosed_closure)
    hKn hKd hKr
  exact ⟨z,hz,N,fun n => hNstep n (V n),hlim⟩

end EMClassification
#print axioms EMClassification.horizon_recurrent_of_open_returns
