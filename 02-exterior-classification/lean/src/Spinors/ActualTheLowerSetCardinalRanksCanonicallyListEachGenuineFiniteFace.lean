import integration_tod3.SpinActualMarkedFourFacesAndSixEdgesForceTheGenuineBoundarySquaredIdentity

/-! The ordered vertices of one actual finite face may be defined by
lower-set cardinality. No independent enumeration is chosen. The rank
is a strict map between finite types of the same cardinal, hence an
order isomorphism. Its inverse is uniquely the increasing vertex list. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {J : Type*} [LinearOrder J]

theorem actual_spin_lower_vertex_count_is_below_its_own_true_face_card
    (s : Finset J) (x : ↥s) : (s.filter (·<x.val)).card<s.card := by
  classical
  have sub : s.filter (·<x.val) ⊆ s := Finset.filter_subset _ _
  apply Finset.card_lt_card (lt_of_le_of_ne sub ?_)
  intro eq
  have h : x.val∈s.filter (·<x.val) := eq.symm ▸ x.property
  exact (lt_irrefl x.val) (Finset.mem_filter.mp h).2

def actualSpinLowerVertexRank (s : Finset J) {n : ℕ} (card : s.card=n) (x : ↥s) : Fin n :=
  ⟨(s.filter (·<x.val)).card,card ▸ actual_spin_lower_vertex_count_is_below_its_own_true_face_card s x⟩

theorem actual_spin_lower_vertex_rank_is_strict_on_the_very_same_finite_face
    (s : Finset J) {n : ℕ} (card : s.card=n) : StrictMono (actualSpinLowerVertexRank s card) := by
  classical
  intro x y hxy
  change (s.filter (·<x.val)).card<(s.filter (·<y.val)).card
  have sub : s.filter (·<x.val) ⊆ s.filter (·<y.val) := by
    intro z hz
    obtain ⟨hs,h⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hs,h.trans (show x.val<y.val from hxy)⟩
  apply Finset.card_lt_card (lt_of_le_of_ne sub ?_)
  intro eq
  have hx : x.val∈s.filter (·<y.val) := Finset.mem_filter.mpr ⟨x.property,hxy⟩
  have hx' : x.val∈s.filter (·<x.val) := eq.symm ▸ hx
  exact (lt_irrefl x.val) (Finset.mem_filter.mp hx').2

def actualSpinLowerVertexRankOrderIso (s : Finset J) {n : ℕ} (card : s.card=n) : ↥s≃o Fin n := by
  let rank := actualSpinLowerVertexRank s card
  have str := actual_spin_lower_vertex_rank_is_strict_on_the_very_same_finite_face s card
  let e : ↥s≃Fin n := Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans card)
  have ir : Injective (rank ∘ e.symm) := str.injective.comp e.symm.injective
  have onto : Surjective rank := by
    intro j
    obtain ⟨x,hx⟩:=ir.bijective_of_finite.2 j
    exact ⟨e.symm x,hx⟩
  exact { toEquiv:=Equiv.ofBijective rank ⟨str.injective,onto⟩, map_rel_iff':=str.le_iff_le }

def actualSpinFiniteFaceIncreasingVertices (s : Finset J) {n : ℕ} (card : s.card=n) : Fin n↪o J :=
  OrderEmbedding.ofStrictMono (fun i=>( (actualSpinLowerVertexRankOrderIso s card).symm i).val)
    (actualSpinLowerVertexRankOrderIso s card).symm.strictMono

theorem actual_spin_increasing_vertex_is_in_the_original_finite_face
    (s : Finset J) {n : ℕ} (card : s.card=n) (i : Fin n) :
    actualSpinFiniteFaceIncreasingVertices s card i∈s :=
  ((actualSpinLowerVertexRankOrderIso s card).symm i).property

private theorem strictlyIncreasingFinIsAtLeastIndex {n : ℕ} (p : Fin n→Fin n) (str : StrictMono p) :
    ∀ i,i≤p i := by
  have h : ∀ k (hk : k<n),k≤(p ⟨k,hk⟩).val := by
    intro k
    induction k with
    | zero => intro hk; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have inside : k<n := (Nat.lt_succ_self k).trans hk
      have growth : (p ⟨k,inside⟩).val<(p ⟨k+1,hk⟩).val :=
        str (show (⟨k,inside⟩:Fin n)<⟨k+1,hk⟩ from Nat.lt_succ_self k)
      exact Nat.succ_le_of_lt ((ih inside).trans_lt growth)
  intro i
  exact h i.val i.isLt

theorem actual_spin_any_increasing_native_listing_of_the_same_cardinality_is_the_single_rank_listing
    (s : Finset J) {n : ℕ} (card : s.card=n) (v : Fin n→J)
    (mem : ∀ i,v i∈s) (sv : StrictMono v) :
    ∀ i,v i=actualSpinFiniteFaceIncreasingVertices s card i := by
  let C := actualSpinLowerVertexRankOrderIso s card
  let f : Fin n→Fin n := fun i=>C ⟨v i,mem i⟩
  have str : StrictMono f := by
    intro i j hij
    exact C.strictMono (show (⟨v i,mem i⟩:↥s)<⟨v j,mem j⟩ from sv hij)
  let q : Fin n ≃o Fin n := {toEquiv:=Equiv.ofBijective f str.injective.bijective_of_finite, map_rel_iff':=str.le_iff_le}
  intro i
  have floor := strictlyIncreasingFinIsAtLeastIndex q q.strictMono i
  have ceil := strictlyIncreasingFinIsAtLeastIndex q.symm q.symm.strictMono (q i)
  rw [q.symm_apply_apply] at ceil
  have eq : f i=i := le_antisymm ceil floor
  have read := congrArg C.symm eq
  rw [show f i=C ⟨v i,mem i⟩ from rfl,C.symm_apply_apply] at read
  exact congrArg Subtype.val read

#print axioms actualSpinLowerVertexRankOrderIso
#print axioms actual_spin_increasing_vertex_is_in_the_original_finite_face
#print axioms actual_spin_any_increasing_native_listing_of_the_same_cardinality_is_the_single_rank_listing
end
end EMClassification.Tod3.SpinObstruction