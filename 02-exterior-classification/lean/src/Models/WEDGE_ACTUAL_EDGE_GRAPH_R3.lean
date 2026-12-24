import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

/-! Neither extra wedge nor false boundary sheet is inserted at
the edge: the lower edge is the true infimum of the selected
vertical exterior side. Its zero trace and Lipschitz price are
read from the same original gap. -/
namespace EMClassification
open Set Filter
open scoped Topology
noncomputable section
set_option maxRecDepth 4180
set_option maxHeartbeats 1880000

theorem original_wedge_exact_edge_of_upward_component
    (d : ℝ→ℝ) (O : Set ℝ) (l h a₀ : ℝ)
    (l₀ : l<a₀) (o : IsOpen O) (ne : O.Nonempty)
    (inbox : ∀x∈O,a₀≤x ∧ x<h)
    (go : ∀x∈O,∀y∈Ioo x h,y∈O)
    (dC : ContinuousOn d (Ioo l h)) (positive : ∀x∈O,0<d x)
    (dclosed : ∀x∈Ioo l h,x∈closure O→0<d x→x∈O) :
    let a := sInf O
    a∈Ioo l h ∧ O=Ioo a h ∧ d a=0 := by
  intro a
  have bdd : BddBelow O := ⟨a₀,fun x h=> (inbox x h).1⟩
  have right : a<h := by
    obtain ⟨x,hx⟩ := ne
    exact (csInf_le bdd hx).trans_lt (inbox x hx).2
  have left : l<a := l₀.trans_le (le_csInf ne (fun x hx=>(inbox x hx).1))
  have notin : a∉O := by
    intro hO
    obtain ⟨ε,eε,B⟩ := Metric.isOpen_iff.mp o a hO
    have inside : a-ε/2∈O := B (by
      rw [Metric.mem_ball,Real.dist_eq,
        show a-ε/2-a= -(ε/2) by ring,abs_neg,abs_of_pos (half_pos eε)]
      linarith only [eε])
    exact (not_le_of_gt (by linarith only [eε] : a-ε/2<a)) (csInf_le bdd inside)
  have same : O=Ioo a h := by
    ext x
    constructor
    · intro hx
      exact ⟨lt_of_le_of_ne (csInf_le bdd hx) (fun e=>notin (e.symm ▸ hx)),(inbox x hx).2⟩
    · intro hx
      obtain ⟨y,hy,yx⟩ := exists_lt_of_csInf_lt ne hx.1
      exact go y hy x ⟨yx,hx.2⟩
  have hclosure : a∈closure O := by
    rw [same,closure_Ioo (ne_of_lt right)]
    exact ⟨le_rfl,right.le⟩
  have V : 0≤d a := by
    have e : Tendsto d (𝓝[O] a) (𝓝 (d a)) :=
      ((dC a ⟨left,right⟩).mono (fun x h=>⟨l₀.trans_le (inbox x h).1,(inbox x h).2⟩))
    have nt : NeBot (𝓝[O] a) := mem_closure_iff_nhdsWithin_neBot.mp hclosure
    have mem : ∀ᶠ x in 𝓝[O] a,x∈O := self_mem_nhdsWithin
    have E : ∀ᶠ x in 𝓝[O] a,0≤d x := mem.mono (fun x hx=>(positive x hx).le)
    exact ge_of_tendsto e E
  have W : d a≤0 := le_of_not_gt (fun q=>notin (dclosed a ⟨left,right⟩ hclosure q))
  exact ⟨⟨left,right⟩,same,le_antisymm W V⟩

theorem original_wedge_actual_edge_Lipschitz
    {E : Type*} [NormedAddCommGroup E] (S : Set E) (A : E→ℝ)
    (d : E→ℝ→ℝ) (C κ : ℝ) (k : 0<κ)
    (trace : ∀u∈S,d u (A u)=0)
    (slope : ∀u∈S,∀v∈S,A u≤A v→κ*(A v-A u)≤d u (A v))
    (lip : ∀u∈S,∀v∈S,∀s,|d u s-d v s|≤C*‖u-v‖) :
    ∀u∈S,∀v∈S,|A u-A v|≤(C/κ)*‖u-v‖ := by
  intro u hu v hv
  rcases le_total (A u) (A v) with q|q
  · have T := (le_abs_self (d u (A v))).trans (by simpa only [trace v hv,sub_zero] using lip u hu v hv (A v))
    have X := (slope u hu v hv q).trans T
    rw [abs_of_nonpos (sub_nonpos.mpr q),neg_sub]
    calc
      A v-A u ≤ (C*‖u-v‖)/κ := (le_div_iff₀ k).2 (by linarith only [X])
      _=(C/κ)*‖u-v‖ := by ring
  · have T := (le_abs_self (d v (A u))).trans (by simpa only [trace u hu,sub_zero,norm_sub_rev v u] using lip v hv u hu (A u))
    have X := (slope v hv u hu q).trans T
    rw [abs_of_nonneg (sub_nonneg.mpr q)]
    calc
      A u-A v ≤ (C*‖u-v‖)/κ := (le_div_iff₀ k).2 (by linarith only [X])
      _=(C/κ)*‖u-v‖ := by ring

end
end EMClassification
#print axioms EMClassification.original_wedge_exact_edge_of_upward_component
#print axioms EMClassification.original_wedge_actual_edge_Lipschitz

