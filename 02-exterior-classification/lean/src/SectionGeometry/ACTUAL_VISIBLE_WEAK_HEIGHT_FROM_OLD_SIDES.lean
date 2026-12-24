import TOD2_WEDGE_NEW_ACTUAL_ACAUSAL_SECTION_PROJECTION
import Mathlib.Topology.Order.Basic

/-! The new weak height is selected by the original past/future
sides in the actual visible vertical interval. This includes
both endpoint alternatives and the collapsed corner, with no
choice of a second height or a second side partition. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology
noncomputable section

def actualS1VisibleWeakHeight {X : Type*} (l r : X→ℝ)
    (P : Set (ℝ×X)) (x : X) : ℝ :=
  sSup (insert (l x) {t : ℝ | t∈Ioo (l x) (r x) ∧ (t,x)∈P})

theorem actualS1_same_weak_height_reads_original_visible_sides
    {X : Type*} (l r : X→ℝ) (L : ∀ x,l x≤r x)
    (P F S : Set (ℝ×X)) (disj : Disjoint P F)
    (down : ∀ x u t,u∈Ioo (l x) (r x)→t∈Ioo (l x) (r x)→u<t→(t,x)∈P→(u,x)∈P)
    (cover : ∀ x t,t∈Ioo (l x) (r x)→(t,x)∈P∨(t,x)∈F∨(t,x)∈S)
    (below : ∀ x t,(t,x)∈S→∀ u∈Ioo (l x) (r x),u<t→(u,x)∈P)
    (above : ∀ x t,(t,x)∈S→∀ u∈Ioo (l x) (r x),t<u→(u,x)∈F)
    (x : X) :
    let s := actualS1VisibleWeakHeight l r P x
    l x≤s ∧ s≤r x ∧
    (∀ t∈Ioo (l x) (r x),(t,x)∈S→s=t) ∧
    (∀ t∈Ioo (l x) (r x),t<s→(t,x)∈P) ∧
    (∀ t∈Ioo (l x) (r x),s<t→(t,x)∈F) := by
  let W := insert (l x) {t : ℝ | t∈Ioo (l x) (r x) ∧ (t,x)∈P}
  let s := sSup W
  have N : W.Nonempty := ⟨l x,mem_insert _ _⟩
  have le (u : ℝ) (U : u∈W) : u≤r x := by
    rcases mem_insert_iff.mp U with E|⟨J,_⟩
    · exact E.symm ▸ L x
    · exact J.2.le
  have B : BddAbove W := ⟨r x,le⟩
  have lower : l x≤s := le_csSup B (mem_insert _ _)
  have upper : s≤r x := csSup_le N le
  have low (t : ℝ) (T : t∈Ioo (l x) (r x)) (U : t<s) : (t,x)∈P := by
    obtain ⟨v,V,Tv⟩ := (lt_csSup_iff B N).mp U
    rcases mem_insert_iff.mp V with E|⟨J,VP⟩
    · exact ((E ▸ Tv).not_ge T.1.le).elim
    · exact down x t v T J Tv VP
  have cut (t : ℝ) (T : t∈Ioo (l x) (r x)) (I : (t,x)∈S) : s=t := by
    apply le_antisymm
    · by_contra! H
      obtain ⟨v,Tv,Vs⟩ := exists_between H
      have V : v∈Ioo (l x) (r x) := ⟨T.1.trans Tv,Vs.trans_le upper⟩
      exact Set.disjoint_left.mp disj (low v V Vs) (above x t I v V Tv)
    · by_contra! H
      obtain ⟨v,Sv,Vt⟩ := exists_between H
      have V : v∈Ioo (l x) (r x) := ⟨lower.trans_lt Sv,Vt.trans T.2⟩
      have Z : v∈W := mem_insert_of_mem _ ⟨V,below x t I v V Vt⟩
      exact Sv.not_ge (le_csSup B Z)
  have top (t : ℝ) (T : t∈Ioo (l x) (r x)) (S' : s<t) : (t,x)∈F := by
    rcases cover x t T with Q|Q|Q
    · exact (S'.not_ge (le_csSup B (mem_insert_of_mem _ ⟨T,Q⟩))).elim
    · exact Q
    · exact (S'.ne (cut t T Q)).elim
  exact ⟨lower,upper,cut,low,top⟩

theorem actualS1_same_weak_height_is_continuous_by_open_original_sides
    {X : Type*} [TopologicalSpace X] (l r : X→ℝ)
    (Lc : Continuous l) (Rc : Continuous r) (L : ∀ x,l x≤r x)
    (P F S : Set (ℝ×X)) (Po : IsOpen P) (Fo : IsOpen F) (disj : Disjoint P F)
    (down : ∀ x u t,u∈Ioo (l x) (r x)→t∈Ioo (l x) (r x)→u<t→(t,x)∈P→(u,x)∈P)
    (cover : ∀ x t,t∈Ioo (l x) (r x)→(t,x)∈P∨(t,x)∈F∨(t,x)∈S)
    (below : ∀ x t,(t,x)∈S→∀ u∈Ioo (l x) (r x),u<t→(u,x)∈P)
    (above : ∀ x t,(t,x)∈S→∀ u∈Ioo (l x) (r x),t<u→(u,x)∈F) :
    Continuous (actualS1VisibleWeakHeight l r P) := by
  let s := actualS1VisibleWeakHeight l r P
  have W x := actualS1_same_weak_height_reads_original_visible_sides l r L P F S disj
    down cover below above x
  rw [continuous_iff_continuousAt]
  intro x
  change Tendsto s (𝓝 x) (𝓝 (s x))
  apply tendsto_order.2
  constructor
  · intro a AS
    by_cases A : a<l x
    · filter_upwards [Lc.continuousAt.tendsto.eventually (Ioi_mem_nhds A)] with y Y
      exact Y.trans_le (W y).1
    · have AX : l x<s x := (le_of_not_gt A).trans_lt AS
      obtain ⟨t,T,U⟩ := exists_between (max_lt AS AX)
      have aT : a<t := (le_max_left _ _).trans_lt T
      have LT : l x<t := (le_max_right _ _).trans_lt T
      have TR : t<r x := U.trans_le (W x).2.1
      have Pe : (t,x)∈P := (W x).2.2.2.1 t ⟨LT,TR⟩ U
      have C : Continuous (fun y : X=>(t,y)) := continuous_const.prodMk continuous_id
      filter_upwards [C.continuousAt.tendsto.eventually (Po.eventually_mem Pe),
        Lc.continuousAt.tendsto.eventually (Iio_mem_nhds LT),
        Rc.continuousAt.tendsto.eventually (Ioi_mem_nhds TR)] with y Y L' R'
      have h : t≤s y := by
        by_contra! H
        exact Set.disjoint_left.mp disj Y ((W y).2.2.2.2 t ⟨L',R'⟩ H)
      exact aT.trans_le h
  · intro b BS
    by_cases B : r x<b
    · filter_upwards [Rc.continuousAt.tendsto.eventually (Iio_mem_nhds B)] with y Y
      exact (W y).2.1.trans_lt Y
    · have BX : s x<r x := BS.trans_le (le_of_not_gt B)
      obtain ⟨t,T,U⟩ := exists_between (lt_min BS BX)
      have Tb : t<b := U.trans_le (min_le_left _ _)
      have TR : t<r x := U.trans_le (min_le_right _ _)
      have LT : l x<t := (W x).1.trans_lt T
      have Fe : (t,x)∈F := (W x).2.2.2.2 t ⟨LT,TR⟩ T
      have C : Continuous (fun y : X=>(t,y)) := continuous_const.prodMk continuous_id
      filter_upwards [C.continuousAt.tendsto.eventually (Fo.eventually_mem Fe),
        Lc.continuousAt.tendsto.eventually (Iio_mem_nhds LT),
        Rc.continuousAt.tendsto.eventually (Ioi_mem_nhds TR)] with y Y L' R'
      have h : s y≤t := by
        by_contra! H
        exact Set.disjoint_left.mp disj ((W y).2.2.2.1 t ⟨L',R'⟩ H) Y
      exact h.trans_lt Tb

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualS1_same_weak_height_reads_original_visible_sides
#print axioms EMClassification.Tod4.actualS1_same_weak_height_is_continuous_by_open_original_sides
