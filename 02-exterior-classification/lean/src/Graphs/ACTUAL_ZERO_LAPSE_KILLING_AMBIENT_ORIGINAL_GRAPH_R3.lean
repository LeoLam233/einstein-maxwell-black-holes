import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_KILLING_LINEAR_NABLA
import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_KILLING_TRACE_COMPONENT_R4
import TOD4_GRAPH_ACTUAL_FRAME_SPLIT_R2

/-! The normal pairing of the actual second Killing
derivative along a graph discards its actual normal
acceleration by Killing skew. It needs no positive lapse. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4300 in
theorem actualGraph_Killing_same_normal_acceleration_slot
    (G : Cov2) (T : SpaceTimeModel→SpaceTimeModel) (j : SpaceModel→SpaceTimeModel)
    (x z : SpaceModel) (n : SpaceTimeModel) (k : ℝ)
    (M : MetricConnectionAt G (j x)) (near : ∀ᶠ y in 𝓝 (j x),MetricConnectionAt G y)
    (TS : ContDiffAt ℝ (1+1) T (j x)) (TK : normKillingNear G T (j x))
    (hj : ContDiffAt ℝ (1+1) j x)
    (hNear : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ j y∧DifferentiableAt ℝ T (j y))
    (A : immersionSecond G j x z z=k • n) :
    chartB G (j x) n
      (normCutPullNabla G j (fun y=>normCutPullNabla G j (T∘j) y z) x z)=
      chartB G (j x) n (normChartNablaTwo G T (j x) (fderiv ℝ j x z) (fderiv ℝ j x z)) := by
  let g := chartB G (j x)
  let B := fderiv ℝ j x z
  have nD := actualGraph_Killing_linear_nabla_is_differentiable G T (j x) M near TS
  have hh := actualGraph_Killing_pullback_second_keeps_actual_acceleration G T j x z z hj hNear nD
  have nn := TK.self_of_nhds n n
  rw [M.symm (normChartNabla G T (j x) n) n] at nn
  have Q : g n (normChartNabla G T (j x) n)=0 := by
    change g n (normChartNabla G T (j x) n)+g n (normChartNabla G T (j x) n)=0 at nn
    linarith only [nn]
  have ns : normChartNabla G T (j x) (k • n)=k • normChartNabla G T (j x) n :=
    map_smul (normChartNablaAsLinear G T (j x)) _ _
  calc
    _ = g n (normChartNablaTwo G T (j x) B B+
        normChartNabla G T (j x) (immersionSecond G j x z z)) :=
      congrArg (g n) hh
    _ = _ := by rw [A,ns,map_add,map_smul,smul_eq_mul,Q,mul_zero,add_zero]

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3400 in
theorem actualGraph_Killing_ambient_trace_same_original_graph_slots
    (hDim : Module.finrank ℝ SpaceTimeModel=4)
    (G : Cov2) (T : SpaceTimeModel→SpaceTimeModel) (j : SpaceModel→SpaceTimeModel)
    (x : SpaceModel) (z : Ix3→SpaceModel) (n : SpaceTimeModel) (k : Ix3→ℝ)
    (M : MetricConnectionAt G (j x)) (near : ∀ᶠ y in 𝓝 (j x),MetricConnectionAt G y)
    (TS : ContDiffAt ℝ (1+1) T (j x)) (TK : normKillingNear G T (j x))
    (hj : ContDiffAt ℝ (1+1) j x)
    (hNear : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ j y∧DifferentiableAt ℝ T (j y))
    (A : ∀ i,immersionSecond G j x (z i) (z i)=k i • n)
    (e : Ix4→SpaceTimeModel) (eN : e 0=n) (eJ : ∀ i : Ix3,e i.succ=fderiv ℝ j x (z i))
    (orth : ∀ a b,chartB G (j x) (e a) (e b)=normDFrame a b) :
    let l := -chartB G (j x) n (T (j x))
    let b := fun i : Ix3=>chartB G (j x) (e i.succ) (T (j x));
    -(∑ i : Ix3,chartB G (j x) n
      (normCutPullNabla G j (fun y=>normCutPullNabla G j (T∘j) y (z i)) x (z i)))=
          l*normActualHamiltonianRicci G (j x) e 0 0+
            ∑ i : Ix3,b i*normActualHamiltonianRicci G (j x) e 0 i.succ := by
  intro l b
  have r (i : Ix3) : chartB G (j x) n
      (normCutPullNabla G j (fun y=>normCutPullNabla G j (T∘j) y (z i)) x (z i))=
      chartB G (j x) (e 0) (normChartNablaTwo G T (j x) (e i.succ) (e i.succ)) := by
    rw [eN,eJ i]
    exact actualGraph_Killing_same_normal_acceleration_slot G T j x (z i) n (k i) M near TS TK hj hNear (A i)
  have V : T (j x)=l • e 0+(∑ i : Ix3,b i • e i.succ) := by
    have h := actualNormalFrame_decompose hDim G (j x) e orth (T (j x))
    simpa only [l,b,eN] using h
  simp_rw [r]
  exact actualGraph_Killing_ambient_trace_in_arbitrary_spacelike_normal_frame G T (j x)
    M near TS TK e orth l b V

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_Killing_same_normal_acceleration_slot
#print axioms EMClassification.Tod4.actualGraph_Killing_ambient_trace_same_original_graph_slots
