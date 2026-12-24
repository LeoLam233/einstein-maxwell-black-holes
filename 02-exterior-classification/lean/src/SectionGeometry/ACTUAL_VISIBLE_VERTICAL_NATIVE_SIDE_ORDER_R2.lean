import TOD4_S1_ACTUAL_TWO_OPEN_SIDES_NO_REVERSE_CROSS_R2
import TOD4_S1_ACTUAL_VISIBLE_WEAK_HEIGHT_FROM_OLD_SIDES

open Set Filter Function
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- The weak-height rule uses the true original past/future
sides on each actual visible vertical interval. The three
monotonicity inputs follow from one oriented local crossing,
and are not imposed separately on the height construction. -/
theorem actualS1_visible_vertical_old_sides_have_genuine_monotone_order
    {M : Type*} [TopologicalSpace M] (P F S : Set M)
    (Po : IsOpen P) (Fo : IsOpen F) (PF : Disjoint P F) (cov : P∪F∪S=univ)
    (e : ℝ→M) (ec : Continuous e) (l r : ℝ)
    (L : ∀ t∈Ioo l r,e t∈S→∀ᶠ u in 𝓝[<] t,e u∈P)
    (R : ∀ t∈Ioo l r,e t∈S→∀ᶠ u in 𝓝[>] t,e u∈F) :
    (∀ u∈Ioo l r,∀ t∈Ioo l r,u<t→e t∈P→e u∈P) ∧
    (∀ t∈Ioo l r,e t∈S→∀ u∈Ioo l r,u<t→e u∈P) ∧
    ∀ t∈Ioo l r,e t∈S→∀ u∈Ioo l r,t<u→e u∈F := by
  have all (t : ℝ) : e t∈P∨e t∈F∨e t∈S := by
    have A : e t∈P∪F∪S := by rw [cov]; exact mem_univ _
    rcases A with (A|B)|C
    · exact Or.inl A
    · exact Or.inr (Or.inl B)
    · exact Or.inr (Or.inr C)
  have lim (u t : ℝ) (U : u∈Ioo l r) (T : t∈Ioo l r) : Icc u t⊆Ioo l r :=
    fun _ Y=>⟨U.1.trans_le Y.1,Y.2.trans_lt T.2⟩
  have noret (u t : ℝ) (U : u∈Ioo l r) (T : t∈Ioo l r) (H : u<t)
      (FU : e u∈F) (PT : e t∈P) : False :=
    actualS1_actual_same_two_open_sides_exclude_a_reverse_crossing P F S Po Fo PF cov
      e ec u t H FU PT (fun a A B=>L a (lim u t U T A) B)
  have two (u t : ℝ) (U : u∈Ioo l r) (T : t∈Ioo l r) (H : u<t)
      (SU : e u∈S) (ST : e t∈S) : False :=
    actualS1_actual_oriented_local_crossings_cannot_occur_twice P F S Po Fo PF cov
      e ec u t H SU ST (fun a A B=>L a (lim u t U T A) B) (fun a A B=>R a (lim u t U T A) B)
  have first (u t : ℝ) (U : u∈Ioo l r) (T : t∈Ioo l r) (H : u<t) (SU : e u∈S) :
      ∃ a∈Ioo u t,e a∈F := by
    have K : ∀ᶠ a in 𝓝 u,a<t := Iio_mem_nhds H
    have A : ∀ᶠ a in 𝓝[>] u,a<t := K.filter_mono nhdsWithin_le_nhds
    have B : ∀ᶠ a in 𝓝[>] u,u<a := self_mem_nhdsWithin
    have R' := R u U SU
    obtain ⟨a,L,RR,X⟩ := (B.and (A.and R')).exists
    exact ⟨a,⟨L,RR⟩,X⟩
  have last (u t : ℝ) (U : u∈Ioo l r) (T : t∈Ioo l r) (H : u<t) (ST : e t∈S) :
      ∃ a∈Ioo u t,e a∈P := by
    have K : ∀ᶠ a in 𝓝 t,u<a := Ioi_mem_nhds H
    have A : ∀ᶠ a in 𝓝[<] t,u<a := K.filter_mono nhdsWithin_le_nhds
    have B : ∀ᶠ a in 𝓝[<] t,a<t := self_mem_nhdsWithin
    have L' := L t T ST
    obtain ⟨a,L,RR,X⟩ := (A.and (B.and L')).exists
    exact ⟨a,⟨L,RR⟩,X⟩
  refine ⟨?_,?_,?_⟩
  · intro u U t T H PT
    rcases all u with PU|FU|SU
    · exact PU
    · exact (noret u t U T H FU PT).elim
    · obtain ⟨a,A,FU⟩ := first u t U T H SU
      exact (noret a t (lim u t U T ⟨A.1.le,A.2.le⟩) T A.2 FU PT).elim
  · intro t T ST u U H
    rcases all u with PU|FU|SU
    · exact PU
    · obtain ⟨a,A,PT⟩ := last u t U T H ST
      exact (noret u a U (lim u t U T ⟨A.1.le,A.2.le⟩) A.1 FU PT).elim
    · exact (two u t U T H SU ST).elim
  · intro t T ST u U H
    rcases all u with PU|FU|SU
    · obtain ⟨a,A,FA⟩ := first t u T U H ST
      exact (noret a u (lim t u T U ⟨A.1.le,A.2.le⟩) U A.2 FA PU).elim
    · exact FU
    · exact (two t u T U H ST SU).elim

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_visible_vertical_old_sides_have_genuine_monotone_order