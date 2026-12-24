import TOD4_GRAPH_ACTUAL_COUNTABLE_COMPACT_EXHAUSTION_DIAGONAL_R2
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Module.Basic

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Metric
open scoped Topology
noncomputable section

/-- One diagonal for all original points of all the actual, possibly
different, fillings.  The returned sequence controls MOVING points
even after taking another subsequence in a tilted or native local
room.  The early zero extensions outside a given filling are never
required to be continuous, and no single filled compact manifold is
used for all the graph heights. -/
theorem c30rTod5_cofinal_actual_heights_with_local_tail_control_have_one_moving_limit
    {B : Type*} [TopologicalSpace B] [SeparableSpace B] [Nonempty B]
    (u : ℕ→B→ℝ)
    (bounded : ∀ x,∃ a b : ℝ,∀ᶠ n in atTop,u n x∈Icc a b)
    (closeBy : ∀ (x : B) (ε : ℝ),0<ε→
      ∃ N : ℕ,∀ᶠ y in 𝓝 x,∀ n≥N,dist (u n y) (u n x)<ε) :
    ∃ (d : ℕ→ℕ) (w : B→ℝ), StrictMono d ∧ Continuous w ∧
      (∀ x, Tendsto (fun n=>u (d n) x) atTop (𝓝 (w x))) ∧
      ∀ (x : B) (j : ℕ→ℕ) (v : ℕ→B),Tendsto j atTop atTop→Tendsto v atTop (𝓝 x)→
        Tendsto (fun n=>u (d (j n)) (v n)) atTop (𝓝 (w x)) := by
  obtain ⟨z,dense⟩ := exists_dense_seq B
  let a : ℕ→ℕ→ℝ := fun k n=>u n (z k)
  have ready (k : ℕ) (r : ℕ→ℕ) (rM : StrictMono r) :
      ∃ (s : ℕ→ℕ) (b : ℝ),StrictMono s ∧
        Tendsto (fun n=>a k (r (s n))) atTop (𝓝 b) := by
    obtain ⟨lo,hi,H⟩ := bounded (z k)
    obtain ⟨N,HN⟩ := eventually_atTop.mp (rM.tendsto_atTop.eventually H)
    let b₀ : ℕ→ℝ := fun n=>a k (r (N+n))
    obtain ⟨b,_,s,sm,sl⟩ :=
      (isCompact_Icc (a:=lo) (b:=hi)).tendsto_subseq (x:=b₀)
        (fun n=>HN _ (Nat.le_add_right _ _))
    exact ⟨fun n=>N+s n,b,(strictMono_nat_of_lt_succ fun n=>
      Nat.add_lt_add_left (sm (Nat.lt_succ_self n)) _),sl⟩
  obtain ⟨d,b,dm,dl⟩ := actualGraph_one_diagonal_for_all_exhaustion_readouts
    (fun _=>ℝ) a ready
  have dL : Tendsto d atTop atTop := dm.tendsto_atTop
  have cauchy (x : B) : CauchySeq (fun n=>u (d n) x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε ε0
    have ε4 : 0<ε/4 := by positivity
    obtain ⟨N,near⟩ := closeBy x (ε/4) ε4
    obtain ⟨y,hy,hyDe⟩ := (mem_closure_iff_nhds.mp (dense x)) _ near
    obtain ⟨k,hk⟩ := hyDe
    subst y
    have HC : ∀ m≥N,dist (u m (z k)) (u m x)<ε/4 := hy
    have D : ∀ᶠ n in atTop,N≤d n := dL.eventually (eventually_ge_atTop N)
    have A : ∀ᶠ n in atTop,dist (u (d n) (z k)) (b k)<ε/4 :=
      (Metric.tendsto_nhds.mp (dl k)) _ ε4
    obtain ⟨J,HJ⟩ := eventually_atTop.mp (D.and A)
    refine ⟨J,?_⟩
    intro m mJ n nJ
    obtain ⟨mN,mb⟩ := HJ _ mJ
    obtain ⟨nN,nb⟩ := HJ _ nJ
    have rm : dist (u (d m) x) (u (d m) (z k))<ε/4 := by
      rw [dist_comm]
      exact HC _ mN
    have rn := HC _ nN
    have mn : dist (u (d m) (z k)) (u (d n) (z k))<ε/2 := by
      have h := dist_triangle (u (d m) (z k)) (b k) (u (d n) (z k))
      rw [dist_comm (b k) (u (d n) (z k))] at h
      linarith only [h,mb,nb]
    have q₁ := dist_triangle (u (d m) x) (u (d m) (z k)) (u (d n) x)
    have q₂ := dist_triangle (u (d m) (z k)) (u (d n) (z k)) (u (d n) x)
    linarith only [q₁,q₂,rm,mn,rn]
  choose w wL using (fun x=>cauchySeq_tendsto_of_complete (cauchy x))
  refine ⟨d,w,dm,?_,wL,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    apply Metric.tendsto_nhds.mpr
    intro ε ε0
    obtain ⟨N,control⟩ := closeBy x (ε/2) (half_pos ε0)
    filter_upwards [control] with y hy
    have T : Tendsto (fun n=>dist (u (d n) y) (u (d n) x)) atTop
        (𝓝 (dist (w y) (w x))) := (wL y).dist (wL x)
    have J : ∀ᶠ n in atTop,dist (u (d n) y) (u (d n) x)≤ε/2 :=
      (dL.eventually (eventually_ge_atTop N)).mono (fun n H=>(hy (d n) H).le)
    exact (le_of_tendsto T J).trans_lt (half_lt_self ε0)
  · intro x l y lL yL
    apply Metric.tendsto_nhds.mpr
    intro ε ε0
    obtain ⟨N,ctrl⟩ := closeBy x (ε/2) (half_pos ε0)
    have af : ∀ᶠ n in atTop,dist (u (d (l n)) x) (w x)<ε/2 :=
      (Metric.tendsto_nhds.mp ((wL x).comp lL)) _ (half_pos ε0)
    have bf : ∀ᶠ n in atTop,N≤d (l n) := (dL.comp lL).eventually (eventually_ge_atTop N)
    filter_upwards [yL.eventually ctrl,bf,af] with n H PN Q
    have R := dist_triangle (u (d (l n)) (y n)) (u (d (l n)) x) (w x)
    linarith only [R,H (d (l n)) PN,Q]

/-- Genuine unchanged coordinate slopes imply the required eventual
equicontinuity, with no fixed constant over the whole open DOC and no
regularity assertion across the radial jump where a graph is extended
by a dummy value. -/
theorem c30rTod5_unchanged_native_chart_slope_pays_its_local_tail_height_control
    {B E : Type*} [TopologicalSpace B] [PseudoMetricSpace E]
    (u : ℕ→B→ℝ) (x : B) (e : B→E) (ec : ContinuousAt e x)
    (N : ℕ) (L : ℝ)
    (price : ∀ᶠ y in 𝓝 x,∀ n≥N,dist (u n y) (u n x)≤L*dist (e y) (e x)) :
    ∀ ε>0,∃ M : ℕ,∀ᶠ y in 𝓝 x,∀ n≥M,dist (u n y) (u n x)<ε := by
  intro ε ε0
  have H : Tendsto (fun y=>L*dist (e y) (e x)) (𝓝 x) (𝓝 0) := by
    simpa only [dist_self,mul_zero] using
      (tendsto_const_nhds (x:=L)).mul (ec.tendsto.dist (tendsto_const_nhds (x:=e x)))
  refine ⟨N,?_⟩
  filter_upwards [price,H.eventually_lt_const ε0] with y P p
  intro n nN
  exact (P n nN).trans_lt p

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_cofinal_actual_heights_with_local_tail_control_have_one_moving_limit
#print axioms EMClassification.Tod4.c30rTod5_unchanged_native_chart_slope_pays_its_local_tail_height_control
