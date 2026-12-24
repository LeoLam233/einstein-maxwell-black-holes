import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_KILLING_AMBIENT_ORIGINAL_GRAPH_R3
import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_KILLING_NORMAL_CODAZZI_TRACE_R3
import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_KILLING_SAME_MIXED_NORMAL_TRACE
import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_PAIR_TRACE_SPLIT

/-! Genuine Jacobi equation for the restricted Killing lapse,
including zeros where the stationary direction is tangent. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem actualGraph_zero_lapse_same_scalar_trace_cancel (N R v Q K C : ℝ)
    (hN : -N=v*Q-C) (hR : -R=v*K+C) : -(N+R)=v*(Q+K) := by
  rw [mul_add]
  linarith only [hN,hR]

set_option maxRecDepth 3900 in
set_option maxHeartbeats 2150000 in
set_option backward.isDefEq.respectTransparency true in

theorem actualGraph_Killing_lapse_Jacobi_without_transverse_assumption
    (hDim : Module.finrank ℝ SpaceTimeModel=4)
    (G : Cov2) (T : SpaceTimeModel→SpaceTimeModel) (j n : SpaceModel→SpaceTimeModel)
    (x : SpaceModel) (z : Ix3→SpaceModel) (k : Ix3→Ix3→SpaceModel→ℝ)
    (M : MetricConnectionAt G (j x)) (near : ∀ᶠ y in 𝓝 (j x),MetricConnectionAt G y)
    (TS : ContDiffAt ℝ (1+1) T (j x)) (TK : normKillingNear G T (j x))
    (hj : ContDiffAt ℝ (1+1) j x) (hn : ContDiffAt ℝ (1+1) n x)
    (hNear : ∀ᶠ y in 𝓝 x,MetricConnectionAt G (j y) ∧ DifferentiableAt ℝ j y ∧
      DifferentiableAt ℝ n y ∧ DifferentiableAt ℝ T (j y))
    (hk : ∀ i l,DifferentiableAt ℝ (k i l) x)
    (hW : ∀ i,(fun y=>normCutPullNabla G j n y (z i))=ᶠ[𝓝 x]
      (fun y=>∑ l : Ix3,k i l y • fderiv ℝ j y (z l)))
    (hSplit : ∀ i l,immersionSecond G j x (z i) (z l)=k i l x • n x)
    (hS : ∀ i l,k i l x=k l i x)
    (e : Ix4→SpaceTimeModel) (eN : e 0=n x)
    (eJ : ∀ i : Ix3,e i.succ=fderiv ℝ j x (z i))
    (orth : ∀ a b,chartB G (j x) (e a) (e b)=normDFrame a b)
    (hCod : ∀ l, (∑ i : Ix3,fderiv ℝ (k i l) x (z i))=
      normActualHamiltonianRicci G (j x) e 0 l.succ) :
    let v := -chartB G (j x) (n x) (T (j x));
    -(∑ i : Ix3,fderiv ℝ (fun y=>fderiv ℝ (graphWrittenPair G j n (T∘j)) y (z i)) x (z i)) =
      v*((∑ i : Ix3,∑ l : Ix3,(k i l x)^2)+normActualHamiltonianRicci G (j x) e 0 0) := by
  intro v
  let V := T∘j
  let g := chartB G (j x)
  let b := fun l : Ix3=>g (e l.succ) (T (j x))
  let Q := ∑ i : Ix3,∑ l : Ix3,(k i l x)^2
  let K := normActualHamiltonianRicci G (j x) e 0
  let N := actualGraphPairTraceN G j n V x z
  let P := actualGraphPairTraceP G j n V x z
  let R := actualGraphPairTraceR G j n V x z
  change -actualGraphPairWrittenTrace G j n V x z=v*(Q+K 0)
  have hnC : -N=v*Q-(∑ l : Ix3,b l*K l.succ) :=
    actualGraph_normal_pair_contracted_codazzi_same_frame G j n x z k (T (j x)) hj hk hW hSplit
      e (fun i=>(eJ i).symm) hCod
  have jD : DifferentiableAt ℝ j x := hNear.self_of_nhds.2.1
  have tD : DifferentiableAt ℝ T (j x) := hNear.self_of_nhds.2.2.2
  have wp (i : Ix3) : normCutPullNabla G j n x (z i)=
      ∑ l : Ix3,k i l x • fderiv ℝ j x (z l) := (hW i).eq_of_nhds
  have hpC : P=0 :=
    actualGraph_Killing_mixed_normal_trace_vanishes_on_same_graph G T j n x z
      (fun i l=>k i l x) M TK jD tD wp hS
  have tN : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ j y ∧ DifferentiableAt ℝ T (j y) :=
    hNear.mono (fun _ D=>⟨D.2.1,D.2.2.2⟩)
  have A (i : Ix3) : immersionSecond G j x (z i) (z i)=k i i x • n x := hSplit i i
  have hrC : -R=v*K 0+(∑ l : Ix3,b l*K l.succ) := by
    unfold R actualGraphPairTraceR V
    exact actualGraph_Killing_ambient_trace_same_original_graph_slots hDim G T j x z (n x)
      (fun i=>k i i x) M near TS TK hj tN A e eN eJ orth
  have vN : ∀ᶠ y in 𝓝 x,MetricConnectionAt G (j y) ∧ DifferentiableAt ℝ j y ∧
      DifferentiableAt ℝ n y ∧ DifferentiableAt ℝ V y :=
    hNear.mono (fun y D=>⟨D.1,D.2.1,D.2.2.1,D.2.2.2.comp y D.2.1⟩)
  have vC : ContDiffAt ℝ (1+1) V x := TS.comp x hj
  have J : actualGraphPairWrittenTrace G j n V x z=N+P+P+R :=
    actualGraph_pair_written_trace_splits_the_same_pulled_connection G j n V x z M vN hj hn vC
  rw [J,hpC,add_zero,add_zero]
  exact actualGraph_zero_lapse_same_scalar_trace_cancel N R v Q (K 0) _ hnC hrC
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_Killing_lapse_Jacobi_without_transverse_assumption
