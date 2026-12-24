import TOD4_GRAPH_ACTUAL_ANGLE_PAIR_DERIVATIVES_R2

/-! The true spacelike graph Hessian trace of the scalar pairing
is split before any curvature, Killing or Codazzi contractions.
The three sums retain the same pulled connection in all slots. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section

def actualGraphPairTraceN (G : Cov2) (j n V : SpaceModel→SpaceTimeModel)
    (x : SpaceModel) (z : Ix3→SpaceModel) : ℝ :=
  ∑ i : Ix3,chartB G (j x) (normCutPullNabla G j
    (fun y=>normCutPullNabla G j n y (z i)) x (z i)) (V x)

def actualGraphPairTraceP (G : Cov2) (j n V : SpaceModel→SpaceTimeModel)
    (x : SpaceModel) (z : Ix3→SpaceModel) : ℝ :=
  ∑ i : Ix3,chartB G (j x) (normCutPullNabla G j n x (z i)) (normCutPullNabla G j V x (z i))

def actualGraphPairTraceR (G : Cov2) (j n V : SpaceModel→SpaceTimeModel)
    (x : SpaceModel) (z : Ix3→SpaceModel) : ℝ :=
  ∑ i : Ix3,chartB G (j x) (n x) (normCutPullNabla G j
    (fun y=>normCutPullNabla G j V y (z i)) x (z i))

def actualGraphPairWrittenTrace (G : Cov2) (j n V : SpaceModel→SpaceTimeModel)
    (x : SpaceModel) (z : Ix3→SpaceModel) : ℝ :=
  ∑ i : Ix3,fderiv ℝ (fun y=>fderiv ℝ (graphWrittenPair G j n V) y (z i)) x (z i)

set_option maxHeartbeats 1550000 in
theorem actualGraph_pair_written_trace_splits_the_same_pulled_connection
    (G : Cov2) (j n V : SpaceModel→SpaceTimeModel) (x : SpaceModel) (z : Ix3→SpaceModel)
    (M : MetricConnectionAt G (j x))
    (H : ∀ᶠ y in 𝓝 x,MetricConnectionAt G (j y) ∧ DifferentiableAt ℝ j y ∧
      DifferentiableAt ℝ n y ∧ DifferentiableAt ℝ V y)
    (hj : ContDiffAt ℝ (1+1) j x) (hn : ContDiffAt ℝ (1+1) n x) (hv : ContDiffAt ℝ (1+1) V x) :
    actualGraphPairWrittenTrace G j n V x z=
      actualGraphPairTraceN G j n V x z+actualGraphPairTraceP G j n V x z+
      actualGraphPairTraceP G j n V x z+actualGraphPairTraceR G j n V x z := by
  unfold actualGraphPairWrittenTrace actualGraphPairTraceN actualGraphPairTraceP actualGraphPairTraceR
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _=>graphWrittenPair_actual_second G j n V x (z i) (z i) M H hj hn hv)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_pair_written_trace_splits_the_same_pulled_connection
