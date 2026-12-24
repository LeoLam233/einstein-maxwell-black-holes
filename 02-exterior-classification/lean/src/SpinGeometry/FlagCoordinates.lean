import C30RSeatSpin.NestedContraction

/-! Direct geometric barycentric refinement on the closed simplex used by the original
capped-spin marking. The construction peels the smallest positive coordinate of
the actual point. No triangulation, inverse or already-subordinate refinement is assumed. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Finset Set Function
open scoped BigOperators
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The unnormalized heights of the flag. The usual barycentric coordinate of
a face is this height times its order. -/
def heightRead (c : Finset J → ℝ) (i : J) : ℝ :=
  ∑ t : Finset J, if i ∈ t then c t else 0

def heightSingle (s : Finset J) (m : ℝ) : Finset J → ℝ := fun t => if t=s then m else 0

theorem heightRead_single (s : Finset J) (m : ℝ) (i : J) :
    heightRead (heightSingle s m) i = if i∈s then m else 0 := by
  classical
  unfold heightRead
  rw [Finset.sum_eq_single s]
  · simp [heightSingle]
  · intro t _ h
    simp [heightSingle,h]
  · simp

theorem heightRead_add (a b : Finset J → ℝ) (i : J) :
    heightRead (a+b) i = heightRead a i + heightRead b i := by
  classical
  unfold heightRead
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h:i∈t <;> simp [h]

/-- Every nonnegative point supported on the given face is a positive
linear combination of indicators of a single nested flag of nonempty
subfaces, without imposing or choosing an order on tied coordinates. -/
theorem exists_nested_heights (s : Finset J) :
    ∀ x : J → ℝ, (∀i,0 ≤ x i) → (∀ i, i∈s ↔ 0<x i) →
    ∃ c : Finset J → ℝ,
      (∀t, 0 ≤ c t) ∧
      (∀t, c t ≠ 0 → t.Nonempty ∧ t ⊆ s) ∧
      (∀ t u, c t ≠ 0 → c u ≠ 0 → t⊆u ∨ u⊆t) ∧ heightRead c = x := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    intro x nonneg support
    by_cases hs:s.Nonempty
    · obtain ⟨a,ha,amin⟩ := Finset.exists_min_image s x hs
      let m := x a
      have mp : 0<m := (support a).1 ha
      let y : J → ℝ := fun i => if i∈s then x i - m else 0
      have yn : ∀i,0≤y i := by
        intro i
        by_cases hi:i∈s
        · simpa [y,hi,m] using sub_nonneg.mpr (amin i hi)
        · simp [y,hi]
      let z := Finset.univ.filter (fun i=>0<y i)
      have yz (i:J) : i∈z ↔ 0<y i := by simp [z]
      have sub : z⊆s := by
        intro i hi
        by_contra no
        have e : y i=0 := ite_eq_right no
        exact (yz i |>.mp hi).ne' e
      have za : a∉z := by simp [z,y,ha,m]
      have strict : z ⊂ s := Finset.ssubset_iff_subset_ne.mpr
        ⟨sub,fun eq=>za (eq ▸ ha)⟩
      obtain ⟨c,cn,cs,chain,read⟩:=ih z strict y yn yz
      let h := c+heightSingle s m
      have cases' (t:Finset J) (ht:h t≠0) : t=s ∨ c t≠0 := by
        by_cases ts:t=s
        · exact Or.inl ts
        · exact Or.inr (by simpa [h,heightSingle,ts] using ht)
      refine ⟨h,?_,?_,?_,?_⟩
      · intro t
        by_cases ts:t=s <;> simp [h,heightSingle,ts,cn,add_nonneg,mp.le]
      · intro t ht
        rcases cases' t ht with rfl | ch
        · exact ⟨hs,Finset.Subset.rfl⟩
        · exact ⟨(cs t ch).1,(cs t ch).2.trans sub⟩
      · intro t u ht hu
        rcases cases' t ht with rfl | ct
        · rcases cases' u hu with rfl | cu
          · exact Or.inl Finset.Subset.rfl
          · exact Or.inr ((cs u cu).2.trans sub)
        · rcases cases' u hu with rfl | cu
          · exact Or.inl ((cs t ct).2.trans sub)
          · exact chain t u ct cu
      · funext i
        rw [show heightRead h i=heightRead c i+heightRead (heightSingle s m) i from heightRead_add ..,
          read, heightRead_single]
        by_cases hi:i∈s
        · simp [y,hi]
        · have xi : x i=0 := le_antisymm (le_of_not_gt (fun h=>(hi ((support i).2 h)))) (nonneg i)
          simp [y,hi,xi]
    · refine ⟨0,by simp,by simp,by simp,?_⟩
      funext i
      have xi : x i=0 := le_antisymm (le_of_not_gt (fun h=>hs ⟨i,(support i).2 h⟩)) (nonneg i)
      simp [heightRead,xi]

#print axioms exists_nested_heights
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin