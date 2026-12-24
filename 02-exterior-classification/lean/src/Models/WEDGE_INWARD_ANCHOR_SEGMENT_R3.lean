import TOD2_WEDGE_TRUE_EPIGRAPH_PATH_R2

/-! Local smooth sheet extension need not use a Whitney
extension theorem: fix a strictly inward anchor and make
one real ODE along each short segment from it. On the
epigraph these segments never leave the physical sheet. -/
namespace EMClassification
open Set Filter Function
open scoped Topology
noncomputable section
set_option maxHeartbeats 1950000

theorem original_wedge_inward_anchor_to_closed_edge_segment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E→ℝ) (S : Set E) (cs : Convex ℝ S) (top C : ℝ)
    (lip : ∀x∈S,∀y∈S,|a x-a y|≤C*‖x-y‖)
    (p q : E×ℝ) (hp : p.1∈S) (hq : q.1∈S) (qAbove : a q.1≤q.2)
    (pTop : p.2<top) (qTop : q.2<top)
    (inward : C*‖p.1-q.1‖<p.2-q.2)
    (t : ℝ) (t0 : 0≤t) (t1 : t<1) :
    (1-t) • p+t • q∈originalWedgeEpigraph a S top := by
  let x := (1-t) • p.1+t • q.1
  let z := (1-t)*p.2+t*q.2
  have tL : 0<1-t := sub_pos.mpr t1
  have xs : x∈S := cs hp hq tL.le t0 (by ring)
  have dist : ‖x-q.1‖=(1-t)*‖p.1-q.1‖ := by
    have f : x-q.1=(1-t) • (p.1-q.1) := by
      unfold x
      calc
        _=(1-t) • p.1+(t • q.1-q.1) := by abel
        _=(1-t) • p.1-(1-t) • q.1 := by
          have eqQ : (1-t) • q.1=q.1-t • q.1 := by rw [sub_smul,one_smul]
          rw [eqQ]
          abel
        _=_ := by rw [smul_sub]
    rw [f,norm_smul,Real.norm_eq_abs,abs_of_pos tL]
  have la := (le_abs_self _).trans (lip x xs q.1 hq)
  rw [dist] at la
  have wa := mul_lt_mul_of_pos_left inward tL
  have lower : a x<z := by
    unfold z
    nlinarith only [la,wa,qAbove]
  have upper : z<top := by
    unfold z
    have p := mul_lt_mul_of_pos_left pTop tL
    have q := mul_le_mul_of_nonneg_left qTop.le t0
    nlinarith only [p,q]
  exact ⟨xs,lower,upper⟩

theorem original_wedge_inward_anchor_to_open_side_all_segment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E→ℝ) (S : Set E) (cs : Convex ℝ S) (top C : ℝ)
    (lip : ∀x∈S,∀y∈S,|a x-a y|≤C*‖x-y‖)
    (p q : E×ℝ) (hp : p.1∈S) (hq : q∈originalWedgeEpigraph a S top)
    (pTop : p.2<top) (inward : C*‖p.1-q.1‖<p.2-q.2) :
    ∀t∈Icc (0:ℝ) 1,(1-t) • p+t • q∈originalWedgeEpigraph a S top := by
  intro t ht
  rcases lt_or_eq_of_le ht.2 with lt | rfl
  · exact original_wedge_inward_anchor_to_closed_edge_segment a S cs top C lip p q
      hp hq.1 hq.2.1.le pTop hq.2.2 inward t ht.1 lt
  · simpa using hq

end
end EMClassification
#print axioms EMClassification.original_wedge_inward_anchor_to_closed_edge_segment
#print axioms EMClassification.original_wedge_inward_anchor_to_open_side_all_segment
