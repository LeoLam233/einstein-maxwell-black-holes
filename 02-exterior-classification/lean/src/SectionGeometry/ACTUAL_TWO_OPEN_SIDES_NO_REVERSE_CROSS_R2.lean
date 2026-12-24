import TOD2_WEDGE_NEW_ACTUAL_ACAUSAL_SECTION_PROJECTION
import Mathlib.Topology.Instances.Real.Lemmas

/-! Once the actual graph is the interface of two global open
sides, an oriented local crossing cannot occur twice on one
original causal arc. The first exit from the future side must
have its preceding points on the past side, a contradiction. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology
noncomputable section

theorem actualS1_actual_same_two_open_sides_exclude_a_reverse_crossing
    {M : Type*} [TopologicalSpace M] (past future H : Set M)
    (P : IsOpen past) (F : IsOpen future) (disj : Disjoint past future)
    (cover : past ∪ future ∪ H=univ)
    (γ : ℝ→M) (C : Continuous γ) (a b : ℝ) (ab : a<b)
    (A : γ a∈future) (B : γ b∈past)
    (left : ∀ t∈Icc a b,γ t∈H→∀ᶠ q in 𝓝[<] t,γ q∈past) :
    False := by
  let K := Icc a b ∩ γ ⁻¹' futureᶜ
  have cK : IsCompact K :=
    isCompact_Icc.inter_right (F.isClosed_compl.preimage C)
  have bK : b∈K := ⟨⟨ab.le,le_rfl⟩,fun H=>Set.disjoint_left.mp disj B H⟩
  obtain ⟨c,cK',minc⟩ := cK.exists_isMinOn ⟨b,bK⟩ continuous_id.continuousOn
  have Fc : γ c∉future := cK'.2
  have ac : a<c := by
    refine lt_of_le_of_ne cK'.1.1 ?_
    intro E
    exact Fc (E ▸ A)
  have p : ∀ᶠ q in 𝓝[<] c,γ q∈past := by
    have u : γ c∈past ∪ future ∪ H := by rw [cover]; exact mem_univ _
    rcases u with (U|V)|W
    · exact ((C.continuousAt.eventually (P.eventually_mem U))).filter_mono nhdsWithin_le_nhds
    · exact (Fc V).elim
    · exact left c cK'.1 W
  have q : ∀ᶠ z in 𝓝[<] c,a<z :=
    (show ∀ᶠ z in 𝓝 c,a<z from Ioi_mem_nhds ac).filter_mono nhdsWithin_le_nhds
  have s : ∀ᶠ z in 𝓝[<] c,z<c := self_mem_nhdsWithin
  obtain ⟨z,Pz,az,zc⟩ : ∃ z : ℝ,γ z∈past ∧ a<z ∧ z<c :=
    (p.and (q.and s)).exists
  have zK : z∈K := ⟨⟨az.le,zc.le.trans cK'.1.2⟩,
    fun H=>Set.disjoint_left.mp disj Pz H⟩
  exact zc.not_ge (minc zK)

theorem actualS1_actual_oriented_local_crossings_cannot_occur_twice
    {M : Type*} [TopologicalSpace M] (past future H : Set M)
    (P : IsOpen past) (F : IsOpen future) (disj : Disjoint past future)
    (cover : past ∪ future ∪ H=univ)
    (γ : ℝ→M) (C : Continuous γ) (a b : ℝ) (ab : a<b)
    (A : γ a∈H) (B : γ b∈H)
    (left : ∀ t∈Icc a b,γ t∈H→∀ᶠ q in 𝓝[<] t,γ q∈past)
    (right : ∀ t∈Icc a b,γ t∈H→∀ᶠ q in 𝓝[>] t,γ q∈future) :
    False := by
  let m := (a+b)/2
  have am : a<m := by dsimp [m]; linarith
  have mb : m<b := by dsimp [m]; linarith
  have aeR := right a ⟨le_rfl,ab.le⟩ A
  have aeL := left b ⟨ab.le,le_rfl⟩ B
  have La : ∀ᶠ r in 𝓝[>] a,r<m :=
    (show ∀ᶠ r in 𝓝 a,r<m from Iio_mem_nhds am).filter_mono nhdsWithin_le_nhds
  have Rb : ∀ᶠ r in 𝓝[<] b,m<r :=
    (show ∀ᶠ r in 𝓝 b,m<r from Ioi_mem_nhds mb).filter_mono nhdsWithin_le_nhds
  have aR : ∀ᶠ r in 𝓝[>] a,a<r := self_mem_nhdsWithin
  have bL : ∀ᶠ r in 𝓝[<] b,r<b := self_mem_nhdsWithin
  obtain ⟨s,Fs,sm,as'⟩ : ∃ s : ℝ,γ s∈future ∧ s<m ∧ a<s :=
    (aeR.and (La.and aR)).exists
  obtain ⟨t,Pt,mt,tb'⟩ : ∃ t : ℝ,γ t∈past ∧ m<t ∧ t<b :=
    (aeL.and (Rb.and bL)).exists
  exact actualS1_actual_same_two_open_sides_exclude_a_reverse_crossing past future H P F disj cover
    γ C s t (sm.trans mt) Fs Pt
    (fun r R=>left r ⟨as'.le.trans R.1,R.2.trans tb'.le⟩)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualS1_actual_same_two_open_sides_exclude_a_reverse_crossing
#print axioms EMClassification.Tod4.actualS1_actual_oriented_local_crossings_cannot_occur_twice
