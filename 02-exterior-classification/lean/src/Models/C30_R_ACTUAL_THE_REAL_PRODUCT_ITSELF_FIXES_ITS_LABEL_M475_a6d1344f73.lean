import TOD2_C30R_ACTUAL_CONNECTED_COFINAL_PRODUCT_TAILS_WITH_GENUINE_SAME_LABEL_MEETINGS_READ_ENTIRELY_IN_THE_SAME_MATERIAL_REFERENCE_M472
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-! The two topological inputs in the same-label comparison have their
ordinary geometric producers. An actual product chart with one closed
deep tail escapes every compact set; one cofinal sequence of truly equal
orbit points already identifies the two end labels, without an equality
of their two depth functions. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Topology
open scoped Topology
noncomputable section

theorem kn_actual_the_true_original_open_product_its_single_closed_deep_tail_and_connected_angles_produce_all_later_connected_escapes
    {Q Ω : Type*} [TopologicalSpace Q] [TopologicalSpace Ω] [PreconnectedSpace Ω]
    (e : OpenPartialHomeomorph Q (ℝ × Ω)) (a b : ℝ) (ab : a < b)
    (target : e.target = Ioi a ×ˢ (univ : Set Ω))
    (closed : IsClosed {q : Q | q∈e.source ∧ b≤(e q).1}) :
    (∀ c≥b,IsPreconnected (actualCommonLabelProductTail e.symm c)) ∧
    (∀ K : Set Q,IsCompact K →
      ∃ c≥b,Disjoint (actualCommonLabelProductTail e.symm c) K) := by
  have targetAbove (c : ℝ) (bc : b ≤ c) : Ioi c ×ˢ (univ : Set Ω) ⊆ e.target := by
    rw [target]
    exact fun w hw=>⟨((ab.trans_le bc).trans (show c<w.1 from hw.1)),hw.2⟩
  constructor
  · intro c bc
    exact (isPreconnected_Ioi.prod isPreconnected_univ).image e.symm
      (e.continuousOn_symm.mono (targetAbove c bc))
  · intro K compact
    let B := {q : Q | q∈e.source ∧ b≤(e q).1}
    have kh : IsCompact (K ∩ B) := compact.inter_right closed
    have good (q : Q) (hq : q∈K∩B) : q∈e.source := hq.2.1
    obtain ⟨d,bound⟩ := (kh.image_of_continuousOn (e.continuousOn.fst.mono good)).bddAbove
    let c := max b d
    have bc : b ≤ c := le_max_left _ _
    refine ⟨c,bc,Set.disjoint_left.mpr ?_⟩
    intro q hq hK
    obtain ⟨⟨t,y⟩,ht,rfl⟩ := hq
    have tv : (t,y) ∈ e.target := targetAbove c bc ht
    have read := e.right_inv tv
    have cb : b ≤ t := bc.trans (show c<t from ht.1).le
    have inB : e.symm (t,y)∈B := by
      refine ⟨e.map_target tv,?_⟩
      rw [read]
      exact cb
    have himg : (e (e.symm (t,y))).1 ∈ (fun q : Q => (e q).1) '' (K ∩ B) :=
      ⟨e.symm (t,y),⟨hK,inB⟩,rfl⟩
    have bd : (e (e.symm (t,y))).1 ≤ d := bound himg
    rw [read] at bd
    exact (not_lt_of_ge (bd.trans (le_max_right b d))) ht.1

/-- The two coordinates may have different radii and angular labels. Their
true matching along a sequence going deep in both coordinates is enough. -/
theorem kn_actual_one_arbitrarily_deep_sequence_of_identical_physical_orbit_points_registers_both_product_end_filters_as_the_same_label
    {Q Ω Ξ : Type*} (X : ℝ × Ω → Q) (J : ℝ × Ξ → Q)
    (u v : ℕ→ℝ) (ω : ℕ→Ω) (η : ℕ→Ξ)
    (ux : Tendsto u atTop atTop) (vj : Tendsto v atTop atTop)
    (same : ∀ n,X (u n,ω n)=J (v n,η n)) :
    ∀ c d : ℝ,(actualCommonLabelProductTail X c ∩ actualCommonLabelProductTail J d).Nonempty := by
  intro c d
  have ha : ∀ᶠ n in atTop,c<u n := ux.eventually (Ioi_mem_atTop c)
  have hb : ∀ᶠ n in atTop,d<v n := vj.eventually (Ioi_mem_atTop d)
  obtain ⟨n,na,nb⟩ := (ha.and hb).exists
  exact ⟨X (u n,ω n),⟨(u n,ω n),⟨na,mem_univ _⟩,rfl⟩,
    ⟨(v n,η n),⟨nb,mem_univ _⟩,(same n).symm⟩⟩

#print axioms kn_actual_the_true_original_open_product_its_single_closed_deep_tail_and_connected_angles_produce_all_later_connected_escapes
#print axioms kn_actual_one_arbitrarily_deep_sequence_of_identical_physical_orbit_points_registers_both_product_end_filters_as_the_same_label
end
end EMClassification.Tod3.Recovery
