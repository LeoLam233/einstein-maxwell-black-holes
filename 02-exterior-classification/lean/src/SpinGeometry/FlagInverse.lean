import C30RSeatSpin.FlagCoordinates

/-! Uniqueness of the positively weighted nested flag. This is a geometric
inverse proof: the least height on a face is its coefficient after all smaller
faces have been removed. It does not choose a total ordering of vertices or
perturb tied heights. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Finset Set Function
open scoped BigOperators
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]

def TopFace (c : Finset J → ℝ) (s : Finset J) : Prop :=
  (∀t, 0≤c t) ∧ (∀ t,c t≠0 → t.Nonempty ∧ t⊆s) ∧
    ∀t u,c t≠0 → c u≠0 → t⊆u ∨ u⊆t

theorem height_le (c : Finset J → ℝ) (pos : ∀t, 0≤c t)
    {t : Finset J} {i : J} (it : i∈t) : c t ≤ heightRead c i := by
  classical
  unfold heightRead
  calc
    _ = (if i∈t then c t else 0) := (ite_eq_left it).symm
    _ ≤ _ := Finset.single_le_sum (f:=fun z:Finset J=>if i∈z then c z else 0)
      (fun z _=> by split <;> simp_all) (Finset.mem_univ t)

theorem height_nonneg (c : Finset J → ℝ) (pos : ∀t,0≤c t) (i : J) : 0≤heightRead c i := by
  unfold heightRead
  exact Finset.sum_nonneg (fun t _=> by split <;> simp_all)

theorem height_outside {c : Finset J → ℝ} {s : Finset J} (h:TopFace c s)
    {i:J} (outside:i∉s) : heightRead c i=0 := by
  unfold heightRead
  apply Finset.sum_eq_zero
  intro t _
  by_cases it:i∈t
  · have z:c t=0 := by
      by_contra key
      exact outside ((h.2.1 t key).2 it)
    simp [z]
  · simp [it]

/-- Some genuine vertex misses every active proper subface: the proper
members of a finite flag have a largest one if any are present. -/
theorem top_read {c : Finset J → ℝ} {s : Finset J}
    (h : TopFace c s) (hs:s.Nonempty) : ∃ i∈s, heightRead c i = c s := by
  classical
  let B := Finset.univ.filter (fun t:Finset J=>c t≠0 ∧ t≠s)
  have wb (t:Finset J) : t∈B ↔ c t≠0 ∧ t≠s := by simp [B]
  have missed : ∃ i∈s, ∀t∈B,i∉t := by
    by_cases has:B.Nonempty
    · obtain ⟨u,hu,umax⟩:=Finset.exists_max_image B Finset.card has
      have hu' := (wb u).1 hu
      have us : u ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨(h.2.1 u hu'.1).2,hu'.2⟩
      obtain ⟨i,ins,notu⟩:=Finset.exists_of_ssubset us
      refine ⟨i,ins,fun t ht it=>?_⟩
      rcases h.2.2 t u ((wb t).1 ht).1 hu'.1 with tu|ut
      · exact notu (tu it)
      · have e:u=t := Finset.eq_of_subset_of_card_le ut (umax t ht)
        exact notu (e ▸ it)
    · obtain ⟨i,ins⟩:=hs
      exact ⟨i,ins,fun t ht=>(has ⟨t,ht⟩).elim⟩
  obtain ⟨i,ins,miss⟩:=missed
  refine ⟨i,ins,?_⟩
  unfold heightRead
  rw [Finset.sum_eq_single s]
  · simp [ins]
  · intro t _ different
    by_cases ct:c t=0
    · simp [ct]
    · simp [miss t ((wb t).2 ⟨ct,different⟩)]
  · simp

def dropFace (c:Finset J→ℝ) (s:Finset J) (t:Finset J) : ℝ := if t=s then 0 else c t

theorem drop_top {c : Finset J → ℝ} {s : Finset J} (h:TopFace c s) :
    TopFace (dropFace c s) s := by
  have old (t:Finset J) (z:dropFace c s t≠0) : c t≠0 := by
    by_cases ts:t=s
    · exact (z (by simp [dropFace,ts])).elim
    · simpa [dropFace,ts] using z
  refine ⟨fun t=>?_,fun t z=>h.2.1 t (old t z),fun t u ht hu=>h.2.2 t u (old t ht) (old u hu)⟩
  by_cases ts:t=s <;> simp [dropFace,ts,h.1]

theorem drop_read (c : Finset J → ℝ) (s : Finset J) (i : J) :
    heightRead c i = heightRead (dropFace c s) i + (if i∈s then c s else 0) := by
  have split:c=dropFace c s + heightSingle s (c s) := by
    funext t
    by_cases ts:t=s <;> simp [dropFace,heightSingle,ts]
  calc
    heightRead c i = heightRead (dropFace c s + heightSingle s (c s)) i :=
      congrArg (fun v=>heightRead v i) split
    _ = _ := by rw [heightRead_add,heightRead_single]

/-- In particular, the barycentric flattening cannot identify two
separate points of the facewise subdivision. -/
theorem heightRead_injective_on_nested_flags (s:Finset J) :
    ∀ c d : Finset J → ℝ, TopFace c s → TopFace d s → heightRead c=heightRead d → c=d := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    intro c d Hc Hd eq
    by_cases hs:s.Nonempty
    · obtain ⟨i,hi,ci⟩:=top_read Hc hs
      obtain ⟨j,hj,dj⟩:=top_read Hd hs
      have cs:c s=d s := le_antisymm
        ((height_le c Hc.1 hj).trans_eq ((congrFun eq j).trans dj))
        ((height_le d Hd.1 hi).trans_eq ((congrFun eq i).symm.trans ci))
      let a:=dropFace c s
      let b:=dropFace d s
      have ha:TopFace a s:=drop_top Hc
      have hb:TopFace b s:=drop_top Hd
      have ab:heightRead a=heightRead b := by
        funext k
        have z:=congrFun eq k
        rw [drop_read c s,drop_read d s,cs] at z
        exact add_right_cancel z
      have ai:heightRead a i=0 := by
        have r:=drop_read c s i
        rw [ci,ite_eq_left hi] at r
        linarith only [r]
      let r:=Finset.univ.filter (fun k=>0<heightRead a k)
      have memr (k:J): k∈r ↔ 0<heightRead a k := by simp [r]
      have small:r ⊂ s := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨?_,fun es=>?_⟩
        · intro k hk
          by_contra no
          exact ((memr k).1 hk).ne' (height_outside ha no)
        · have mem : i∈r := es ▸ hi
          exact ((memr i).1 mem).ne' ai
      have huA : TopFace a r := by
        refine ⟨ha.1,?_,ha.2.2⟩
        intro t ht
        refine ⟨(ha.2.1 _ ht).1,fun k hk=>(memr k).2 ?_⟩
        exact (lt_of_le_of_ne (ha.1 t) ht.symm).trans_le (height_le a ha.1 hk)
      have huB : TopFace b r := by
        refine ⟨hb.1,?_,hb.2.2⟩
        intro t ht
        refine ⟨(hb.2.1 _ ht).1,fun k hk=>(memr k).2 ?_⟩
        rw [ab]
        exact (lt_of_le_of_ne (hb.1 t) ht.symm).trans_le (height_le b hb.1 hk)
      have H := ih r small a b huA huB ab
      funext t
      by_cases ts:t=s
      · simpa [ts] using cs
      · simpa [a,b,dropFace,ts] using congrFun H t
    · funext t
      have z (f:Finset J→ℝ) (h:TopFace f s) : f t=0 := by
        by_contra nt
        obtain ⟨k,hk⟩ := (h.2.1 t nt).1
        exact hs ⟨k,(h.2.1 t nt).2 hk⟩
      rw [z _ Hc,z _ Hd]

#print axioms heightRead_injective_on_nested_flags
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin