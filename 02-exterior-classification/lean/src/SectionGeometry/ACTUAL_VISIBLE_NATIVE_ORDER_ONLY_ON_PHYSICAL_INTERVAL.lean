import TOD4_S1_ACTUAL_VISIBLE_VERTICAL_NATIVE_SIDE_ORDER_R2

open Set Filter Function
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- One needs actual continuity only in the visible region. The
auxiliary clamp modifies no relevant point or any oriented crossing
used in the two-open-side argument. -/
theorem actualS1_visible_vertical_native_order_from_continuousOn
    {M : Type*} [TopologicalSpace M] (P F S : Set M)
    (Po : IsOpen P) (Fo : IsOpen F) (PF : Disjoint P F) (cov : P∪F∪S=univ)
    (e : ℝ→M) (l r : ℝ) (ec : ContinuousOn e (Ioo l r))
    (L : ∀ t∈Ioo l r,e t∈S→∀ᶠ u in 𝓝[<] t,e u∈P)
    (R : ∀ t∈Ioo l r,e t∈S→∀ᶠ u in 𝓝[>] t,e u∈F) :
    (∀ u∈Ioo l r,∀ t∈Ioo l r,u<t→e t∈P→e u∈P) ∧
    (∀ t∈Ioo l r,e t∈S→∀ u∈Ioo l r,u<t→e u∈P) ∧
    ∀ t∈Ioo l r,e t∈S→∀ u∈Ioo l r,t<u→e u∈F := by
  have compactOrder (u t : ℝ) (U : u∈Ioo l r) (T : t∈Ioo l r) (J : u<t) :
      (e t∈P→e u∈P) ∧ (e t∈S→e u∈P) ∧ (e u∈S→e t∈F) := by
    obtain ⟨a,la,au⟩ := exists_between U.1
    obtain ⟨b,tb,br⟩ := exists_between T.2
    have A : a≤b := ((au.trans J).trans tb).le
    let f : ℝ→ℝ := fun s=>max a (min s b)
    have F' (s : ℝ) : f s∈Ioo l r :=
      ⟨la.trans_le (le_max_left _ _),(max_le A (min_le_right _ _)).trans_lt br⟩
    have fc : Continuous f := continuous_const.max (continuous_id.min continuous_const)
    have E (s : ℝ) (X : s∈Ioo a b) : f s=s := by
      dsimp only [f]
      rw [min_eq_left X.2.le,max_eq_right X.1.le]
    let ef := e∘f
    have C : Continuous ef := ec.comp_continuous fc F'
    have W : Ioo a b⊆Ioo l r := fun _ X=>⟨la.trans X.1,X.2.trans br⟩
    have G (s : ℝ) (X : s∈Ioo a b) : ∀ᶠ v in 𝓝 s,ef v=e v := by
      filter_upwards [isOpen_Ioo.eventually_mem X] with v V
      exact congrArg e (E v V)
    have L' (s : ℝ) (X : s∈Ioo a b) (Y : ef s∈S) :
        ∀ᶠ z in 𝓝[<] s,ef z∈P := by
      change e (f s)∈S at Y
      rw [E s X] at Y
      filter_upwards [(G s X).filter_mono nhdsWithin_le_nhds,L s (W X) Y] with z Z Pz
      exact Z.symm ▸ Pz
    have R' (s : ℝ) (X : s∈Ioo a b) (Y : ef s∈S) :
        ∀ᶠ z in 𝓝[>] s,ef z∈F := by
      change e (f s)∈S at Y
      rw [E s X] at Y
      filter_upwards [(G s X).filter_mono nhdsWithin_le_nhds,R s (W X) Y] with z Z Fz
      exact Z.symm ▸ Fz
    have U' : u∈Ioo a b := ⟨au,J.trans tb⟩
    have T' : t∈Ioo a b := ⟨au.trans J,tb⟩
    obtain ⟨D,N,M⟩ := actualS1_visible_vertical_old_sides_have_genuine_monotone_order
      P F S Po Fo PF cov ef C a b L' R'
    have Eu : ef u=e u := congrArg e (E u U')
    have Et : ef t=e t := congrArg e (E t T')
    rw [←Eu,←Et]
    exact ⟨D u U' t T' J,fun h=>N t T' h u U' J,fun h=>M u U' h t T' J⟩
  exact ⟨fun u U t T J=>(compactOrder u t U T J).1,
    fun t T S u U J=>(compactOrder u t U T J).2.1 S,
    fun t T S u U J=>(compactOrder t u T U J).2.2 S⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_visible_vertical_native_order_from_continuousOn