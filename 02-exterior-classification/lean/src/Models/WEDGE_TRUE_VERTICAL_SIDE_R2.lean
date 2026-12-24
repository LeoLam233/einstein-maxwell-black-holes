import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

/-! C30R L1043–55: a chosen local exterior side cannot
exit upward while its actual sheet gap has a uniformly
positive vertical derivative. No regularity at the edge
is assumed beyond the original continuous gap. -/
namespace EMClassification
open Set Filter
open scoped Topology
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000

theorem original_wedge_true_vertical_no_early_exit
    (d : ℝ→ℝ) (O : Set ℝ) (l h κ a b : ℝ)
    (cont : ContinuousOn d (Ioo l h)) (oO : IsOpen O)
    (side : ∀s∈O,0<d s)
    (closed : ∀s∈Ioo l h,s∈closure O→0<d s→s∈O)
    (jet : ∀s∈O,∃v,HasDerivAt d v s ∧ κ≤v)
    (k : 0<κ) (ha : a∈Ioo l h) (hb : b∈Ioo l h) (ab : a≤b) (oa : a∈O) :
    Icc a b⊆O := by
  classical
  let Q := {t:ℝ | t∈Icc a b ∧ Icc a t⊆O}
  have A : a∈Q := ⟨⟨le_rfl,ab⟩,fun x H=>(le_antisymm H.2 H.1).symm ▸ oa⟩
  have ne : Q.Nonempty := ⟨a,A⟩
  have up : BddAbove Q := ⟨b,fun q hq=>hq.1.2⟩
  let c := sSup Q
  have ac : a≤c := le_csSup up A
  have cb : c≤b := csSup_le ne (fun q hq=>hq.1.2)
  have lc : c∈Ioo l h := ⟨ha.1.trans_le ac,cb.trans_lt hb.2⟩
  have below : Ico a c⊆O := by
    intro s hs
    obtain ⟨t,ht,st⟩ := exists_lt_of_lt_csSup ne hs.2
    exact ht.2 ⟨hs.1,st.le⟩
  have oc : c∈O := by
    rcases lt_or_eq_of_le ac with ac' | e
    · have cc : c∈closure O := (closure_mono below)
        (by rw [closure_Ico ac'.ne];exact ⟨ac,le_rfl⟩)
      have cont' : ContinuousOn d (Icc a c) := cont.mono
        (fun q hq=>⟨ha.1.trans_le hq.1,hq.2.trans_lt lc.2⟩)
      have D : DifferentiableOn ℝ d (Ioo a c) := fun q hq=>by
        obtain ⟨v,dv,_⟩ := jet q (below ⟨hq.1.le,hq.2⟩)
        exact dv.differentiableAt.differentiableWithinAt
      obtain ⟨q,hq,V⟩ := exists_deriv_eq_slope d ac' cont' D
      obtain ⟨v,dv,kv⟩ := jet q (below ⟨hq.1.le,hq.2⟩)
      rw [dv.deriv] at V
      have S : κ*(c-a)≤d c-d a := (le_div_iff₀ (sub_pos.mpr ac')).1 (V ▸ kv)
      exact closed c lc cc (by nlinarith only [S,side a oa,mul_pos k (sub_pos.mpr ac')])
    · exact e ▸ oa
  have inside : Icc a c⊆O := by
    intro q hq
    rcases lt_or_eq_of_le hq.2 with t|e
    · exact below ⟨hq.1,t⟩
    · exact e.symm ▸ oc
  have eq : c=b := by
    by_contra hcb
    have cb' : c<b := lt_of_le_of_ne cb hcb
    obtain ⟨ε,eε,ball⟩ := Metric.isOpen_iff.mp oO c oc
    let z := min b (c+ε/2)
    have cz : c<z := lt_min cb' (by linarith)
    have zb : z≤b := min_le_left _ _
    have Z : z∈Q := by
      refine ⟨⟨ac.trans cz.le,zb⟩,?_⟩
      intro m hm
      rcases le_or_gt m c with leC | gtC
      · exact inside ⟨hm.1,leC⟩
      · apply ball
        rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr gtC.le)]
        have M := hm.2.trans (min_le_right b (c+ε/2))
        linarith only [M,eε]
    exact (not_le_of_gt cz) (le_csSup up Z)
  simpa only [eq] using inside

theorem original_wedge_true_vertical_gap_meets_edge
    (d : ℝ→ℝ) (l h κ a b : ℝ) (_k : 0≤κ)
    (ab : a<b) (ha : a∈Ioo l h) (hb : b∈Ioo l h)
    (cont : ContinuousOn d (Ioo l h))
    (d0 : d a=0) (jets : ∀s∈Ioo a b,∃v,HasDerivAt d v s ∧ κ≤v) :
    κ*(b-a)≤d b := by
  have D : DifferentiableOn ℝ d (Ioo a b) := fun s hs=>by
    obtain ⟨v,dv,_⟩ := jets s hs
    exact dv.differentiableAt.differentiableWithinAt
  have c : ContinuousOn d (Icc a b) := cont.mono (fun s hs=>
    ⟨ha.1.trans_le hs.1,hs.2.trans_lt hb.2⟩)
  obtain ⟨q,hq,m⟩ := exists_deriv_eq_slope d ab c D
  obtain ⟨v,dv,V⟩ := jets q hq
  rw [dv.deriv,d0,sub_zero] at m
  exact (le_div_iff₀ (sub_pos.mpr ab)).1 (m ▸ V)

end
end EMClassification
#print axioms EMClassification.original_wedge_true_vertical_no_early_exit
#print axioms EMClassification.original_wedge_true_vertical_gap_meets_edge

