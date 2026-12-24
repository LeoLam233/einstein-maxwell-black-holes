import Mathlib.Topology.MetricSpace.Basic
import NULL_AREA_BOX_CONE_R3
import Mathlib.Tactic.Linarith

open Set Filter Function Metric
open scoped Topology
namespace EMClassification

variable {X : Type*} [MetricSpace X]

/-- A continuous height whose strict subgraph describes the original
local past has precisely its own graph as the boundary in the box. -/
theorem localPastBox_frontier_of_graph {Q : Set (ℝ × X)} (ho : IsOpen Q)
    {b : X → ℝ} (hb : Continuous b) {l u : ℝ}
    (hread : ∀ t ∈ Ioo l u, ∀ x, (t,x) ∈ Q ↔ t < b x)
    {t : ℝ} (ht : t ∈ Ioo l u) (x : X) :
    (t,x) ∈ frontier Q ↔ t = b x := by
  constructor
  · intro h
    have hnot : (t,x) ∉ Q := by simpa only [ho.interior_eq] using h.2
    have hle : b x ≤ t := le_of_not_gt (fun ht' => hnot ((hread t ht x).2 ht'))
    by_contra hne
    have hlt : b x < t := lt_of_le_of_ne hle (Ne.symm hne)
    let R := (Ioo l u ×ˢ (univ : Set X)) ∩
      (fun q : ℝ × X => q.1 - b q.2) ⁻¹' Ioi (0:ℝ)
    have hR : IsOpen R := (isOpen_Ioo.prod isOpen_univ).inter
      (isOpen_Ioi.preimage (continuous_fst.sub (hb.comp continuous_snd)))
    have hr : (t,x) ∈ R := ⟨⟨ht,mem_univ _⟩,sub_pos.mpr hlt⟩
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hR.mem_nhds hr)
    obtain ⟨q,hq,hqd⟩ := Metric.mem_closure_iff.mp h.1 ε hε
    have hqd' : q ∈ Metric.ball (t,x) ε := by simpa only [Metric.mem_ball,dist_comm] using hqd
    have hqr := hball hqd'
    have hbq := (hread q.1 hqr.1.1 q.2).mp hq
    have hqb : b q.2 < q.1 := sub_pos.mp hqr.2
    exact (lt_asymm hbq hqb)
  · intro he
    have hnot : (t,x) ∉ interior Q := by
      rw [ho.interior_eq,hread t ht x,he]
      exact lt_irrefl _
    refine ⟨Metric.mem_closure_iff.mpr ?_,hnot⟩
    intro ε hε
    let δ := min (ε/2) ((t-l)/2)
    have hp : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr ht.1))
    have hδε : δ ≤ ε/2 := min_le_left _ _
    have hδl : δ ≤ (t-l)/2 := min_le_right _ _
    have hI : t-δ ∈ Ioo l u := ⟨by linarith only [ht.1,hδl],by linarith only [ht.2,hp]⟩
    refine ⟨(t-δ,x),(hread _ hI _).mpr (by linarith only [he,hp]),?_⟩
    rw [Prod.dist_eq,max_lt_iff,dist_self]
    refine ⟨?_,hε⟩
    change dist t (t-δ) < ε
    rw [Real.dist_eq,show t-(t-δ) = δ by ring,abs_of_pos hp]
    linarith only [hδε,hε]

end EMClassification

#print axioms EMClassification.localPastBox_frontier_of_graph
