import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.ContinuousOn

open Set Filter
open scoped Topology
namespace EMClassification

/-- A connected segment in one genuine evenly covered site cannot change
sheets after the initial lifted endpoint has selected its sheet. -/
theorem actualCoverSegment_staysSheet
    {A X I : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (s : Set A) (hs : IsPreconnected s) (f : A → X) (hf : ContinuousOn f s)
    (W : I → Set X) (hW : ∀ i, IsOpen (W i))
    (hdis : Pairwise fun i j => Disjoint (W i) (W j))
    (hcover : MapsTo f s (⋃ i, W i)) {a : A} (ha : a ∈ s)
    (i : I) (hi : f a ∈ W i) : MapsTo f s (W i) := by
  let V := ⋃ j : {j : I // j ≠ i}, W j.val
  have hV : IsOpen V := isOpen_iUnion (fun j => hW j.val)
  have hsplit : f '' s ⊆ W i ∪ V := by
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover ht)
    by_cases hji : j = i
    · subst j
      exact Or.inl hj
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩)
  intro b hb
  by_contra hn
  have hbV : f b ∈ V := (hsplit ⟨b,hb,rfl⟩).resolve_left hn
  obtain ⟨z,_,hzI,hzV⟩ := (hs.image f hf) (W i) V (hW i) hV hsplit
    ⟨f a,⟨a,ha,rfl⟩,hi⟩ ⟨f b,⟨b,hb,rfl⟩,hbV⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hzV
  exact (Set.disjoint_left.mp (hdis (Ne.symm j.property))) hzI hj

/-- Propagate the actual lifted endpoint through the inverse of the
same sheet. Only convergence on the base chart is required. -/
theorem actualCoverSheet_liftEndpoint_tendsto
    {A X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {l : Filter A} (p : Y → X) (q : X → Y) (U : Set X) (W : Set Y)
    (hU : IsOpen U) (hq : ContinuousOn q U) (hl : EqOn (q ∘ p) id W)
    (γ : A → Y) (x : X) (hx : x ∈ U)
    (hbase : Tendsto (fun k => p (γ k)) l (𝓝 x))
    (hsheet : ∀ᶠ k in l, γ k ∈ W) :
    Tendsto γ l (𝓝 (q x)) := by
  have hqAt : ContinuousAt q x := (hq x hx).continuousAt (hU.mem_nhds hx)
  have h := hqAt.tendsto.comp hbase
  exact h.congr' (hsheet.mono (fun k hk => (hl hk : q (p (γ k)) = γ k)))

/-- Induction along one finite subdivision of the projected limit path.
Only the base convergence at the endpoints and eventual membership of
the base curves in the selected evenly covered sites are used. -/
theorem actualCoverSegments_liftEndpoints_tendsto
    {A X Y I : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    {l : Filter ℕ} (p : Y → X) (γ : ℕ → A → Y)
    (t : ℕ → A) (s : ℕ → Set A) (x : ℕ → X) (z : ℕ → Y) (N : ℕ)
    (hinit : Tendsto (fun k => γ k (t 0)) l (𝓝 (z 0)))
    (hbase : ∀ j ≤ N, Tendsto (fun k => p (γ k (t j))) l (𝓝 (x j)))
    (W : ℕ → I → Set Y) (U : ℕ → Set X) (q : ℕ → X → Y) (i : ℕ → I)
    (hseg : ∀ j < N, IsPreconnected (s j) ∧ t j ∈ s j ∧ t (j+1) ∈ s j)
    (hcont : ∀ j < N, ∀ k, ContinuousOn (γ k) (s j))
    (hcover : ∀ j < N, ∀ᶠ k in l, MapsTo (γ k) (s j) (⋃ i', W j i'))
    (hW : ∀ j < N, ∀ i', IsOpen (W j i'))
    (hdis : ∀ j < N, Pairwise fun i₁ i₂ => Disjoint (W j i₁) (W j i₂))
    (hread : ∀ j < N, z j ∈ W j (i j) ∧ x (j+1) ∈ U j ∧ q j (x (j+1)) = z (j+1))
    (hU : ∀ j < N, IsOpen (U j))
    (hq : ∀ j < N, ContinuousOn (q j) (U j))
    (hleft : ∀ j < N, EqOn (q j ∘ p) id (W j (i j))) :
    ∀ j ≤ N, Tendsto (fun k => γ k (t j)) l (𝓝 (z j)) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact hinit
  | succ j ih =>
    intro hj
    have hj' : j < N := Nat.lt_of_succ_le hj
    obtain ⟨hs,ht,ht'⟩ := hseg j hj'
    obtain ⟨hzi,hxi,heq⟩ := hread j hj'
    have hstart : ∀ᶠ k in l, γ k (t j) ∈ W j (i j) :=
      (ih hj'.le) ((hW j hj' (i j)).mem_nhds hzi)
    have hend : ∀ᶠ k in l, γ k (t (j+1)) ∈ W j (i j) := by
      filter_upwards [hcover j hj',hstart] with k hk hki
      exact actualCoverSegment_staysSheet (s j) hs (γ k) (hcont j hj' k)
        (W j) (hW j hj') (hdis j hj') hk ht (i j) hki ht'
    rw [← heq]
    exact actualCoverSheet_liftEndpoint_tendsto p (q j) (U j) (W j (i j))
      (hU j hj') (hq j hj') (hleft j hj') (fun k => γ k (t (j+1))) (x (j+1)) hxi
      (hbase (j+1) hj) hend

end EMClassification

#print axioms EMClassification.actualCoverSegment_staysSheet
#print axioms EMClassification.actualCoverSheet_liftEndpoint_tendsto
#print axioms EMClassification.actualCoverSegments_liftEndpoints_tendsto
