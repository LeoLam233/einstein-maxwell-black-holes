import TOD4_TOD5_GRAPH_ACTUAL_ONE_SAME_TILTED_EXHAUSTION_SUBSEQUENCE_CONVERGES_TO_A_SMOOTH_PHYSICAL_MAXIMAL_JET_R5
import TOD4_TOD5_GRAPH_ACTUAL_THE_FOUR_TRUE_TILTED_LIMIT_SLOTS_READ_THE_ORIGINAL_PHYSICAL_LAPSE_ON_THE_SAME_EXHAUSTION_POINTS_R3

namespace EMClassification.Tod4
open Set Filter Function Metric Topology
open Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff
noncomputable section

/-- Uniform Holder regularity on the original chart makes a
moving sample point converge to the same physical coefficient
as the fixed base evaluation. There is no second subsequence. -/
theorem actualGraph_same_Holder_slot_has_the_same_limit_at_its_moving_root
    (S : Set SpaceModel) (α C : ℝ) (α₀ : 0<α)
    (f : ℕ→SpaceModel→ℝ) (a : ℕ→SpaceModel) (x : SpaceModel) (X : x∈S) (z : ℝ)
    (AC : Tendsto a atTop (𝓝 x)) (AS : ∀ᶠ n in atTop,a n∈S)
    (H : ∀ n,ActualGraphLocalScalarHolderBound S α C (f n))
    (L : Tendsto (fun n=>f n x) atTop (𝓝 z)) :
    Tendsto (fun n=>f n (a n)) atTop (𝓝 z) := by
  have d : Tendsto (fun n=>‖a n-x‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (AC.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ=>x) atTop (𝓝 x))).norm
  have Z : Tendsto (fun n=>C*‖a n-x‖^α) atTop (𝓝 0) := by
    have K := ((continuous_id.continuousAt (x:=(0:ℝ))).rpow_const (Or.inr α₀.le)).tendsto.const_mul C
    have E : Tendsto (fun t : ℝ=>C*t^α) (𝓝 (0:ℝ)) (𝓝 0) := by
      simpa only [id_eq,Real.zero_rpow α₀.ne',mul_zero] using K
    exact E.comp d
  apply Metric.tendsto_nhds.mpr
  intro ε ε₀
  have e := half_pos ε₀
  filter_upwards [AS,Z.eventually (Iio_mem_nhds e),Metric.tendsto_nhds.mp L (ε/2) e] with n N small l
  have Hn := (H n).2 (a n) N x X
  rw [←Real.dist_eq] at Hn
  exact (dist_triangle _ (f n x) _).trans_lt
    (by linarith only [Hn,show C*‖a n-x‖^α<ε/2 from small,l])

set_option maxHeartbeats 4000000 in
/-- Take the actual bad-height sequence at changing points
and then the very same tilted compactness subsequence.
The whole geometric jet at those exact roots converges
to the one jet of the actual limiting graph at its center. -/
theorem actualGraph_all_same_tilted_full_jets_can_be_read_at_their_actual_changing_lapse_roots
    (S : Set SpaceModel) (α C : ℝ) (α₀ : 0<α)
    (u : ℕ→SpaceModel→ℝ) (hu : ∀ n,ActualGraphLocalScalarHolderBound S α C (u n))
    (hD : ∀ n i,ActualGraphLocalScalarHolderBound S α C (chartDirectional (endUnitAxis i) (u n)))
    (a : ℕ→SpaceModel) (x : SpaceModel) (X : x∈S) (w : SpaceModel→ℝ)
    (AC : Tendsto a atTop (𝓝 x)) (AS : ∀ᶠ n in atTop,a n∈S)
    (L : Tendsto (fun n=>actualGraphFullJetDisplay (u n) x) atTop (𝓝 (actualGraphFullJetDisplay w x))) :
    Tendsto (fun n=>actualGraphFullJetDisplay (u n) (a n)) atTop (𝓝 (actualGraphFullJetDisplay w x)) := by
  let J := actualGraphFullJetDisplay w x
  have val : Tendsto (fun n=>u n x) atTop (𝓝 (w x)) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp L
  have val' := actualGraph_same_Holder_slot_has_the_same_limit_at_its_moving_root S α C α₀
    u a x X (w x) AC AS hu val
  have slot (i : Ix3) : Tendsto (fun n=>(actualGraphFullJetDisplay (u n) (a n)).2.2 i) atTop
      (𝓝 (J.2.2 i)) := by
    have E : Continuous (fun z : ActualGraphFullJet=>z.2.2 i) :=
      (PiLp.continuous_apply 2 (fun _ : Ix3=>ℝ) i).comp (continuous_snd.comp continuous_snd)
    have v : Tendsto (fun n=>(actualGraphFullJetDisplay (u n) x).2.2 i) atTop (𝓝 (J.2.2 i)) :=
      E.continuousAt.tendsto.comp L
    have f : Tendsto (fun n=>chartDirectional (endUnitAxis i) (u n) x) atTop (𝓝 (J.2.2 i)) := by
      convert v using 1
      funext n
      exact (actualGraph_same_regraph_actual_slope_in_Appendix_axis (u n) x i).symm
    have a' := actualGraph_same_Holder_slot_has_the_same_limit_at_its_moving_root S α C α₀
      (fun n=>chartDirectional (endUnitAxis i) (u n)) a x X (J.2.2 i) AC AS (fun n=>hD n i) f
    simpa only [actualGraph_same_regraph_actual_slope_in_Appendix_axis,chartDirectional] using a'
  have grad : Tendsto (fun n=>(actualGraphFullJetDisplay (u n) (a n)).2.2) atTop (𝓝 J.2.2) := by
    have P := tendsto_pi_nhds.mpr slot
    exact (PiLp.continuous_toLp 2 (fun _ : Ix3=>ℝ)).continuousAt.tendsto.comp P
  exact AC.prodMk_nhds (val'.prodMk_nhds grad)

theorem actualGraph_same_moving_true_bad_roots_force_the_lapse_of_the_fixed_tilted_limit_to_vanish
    (S : Set SpaceModel) (α C : ℝ) (α₀ : 0<α)
    (u : ℕ→SpaceModel→ℝ) (hu : ∀ n,ActualGraphLocalScalarHolderBound S α C (u n))
    (hD : ∀ n i,ActualGraphLocalScalarHolderBound S α C (chartDirectional (endUnitAxis i) (u n)))
    (a : ℕ→SpaceModel) (x : SpaceModel) (X : x∈S) (w : SpaceModel→ℝ)
    (AC : Tendsto a atTop (𝓝 x)) (AS : ∀ᶠ n in atTop,a n∈S)
    (L : Tendsto (fun n=>actualGraphFullJetDisplay (u n) x) atTop (𝓝 (actualGraphFullJetDisplay w x)))
    (V : Set ActualGraphFullJet)
    (J : ∀ᶠ n in atTop,actualGraphFullJetDisplay (u n) (a n)∈V)
    (q : ℕ→ActualGraphFullJet→ℝ) (q₀ : ActualGraphFullJet→ℝ)
    (qc : ContinuousAt q₀ (actualGraphFullJetDisplay w x))
    (qL : ∀ ε>0,∀ᶠ n in atTop,∀ y∈V,dist (q n y) (q₀ y)<ε)
    (zero : Tendsto (fun n=>q n (actualGraphFullJetDisplay (u n) (a n))) atTop (𝓝 0)) :
    q₀ (actualGraphFullJetDisplay w x)=0 := by
  have jet := actualGraph_all_same_tilted_full_jets_can_be_read_at_their_actual_changing_lapse_roots
    S α C α₀ u hu hD a x X w AC AS L
  exact tendsto_nhds_unique
    (actualGraph_same_written_uniform_slot_limit_can_be_read_at_the_true_moving_graph_points
      V _ _ jet J q q₀ qc qL) zero

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_same_Holder_slot_has_the_same_limit_at_its_moving_root
#print axioms EMClassification.Tod4.actualGraph_all_same_tilted_full_jets_can_be_read_at_their_actual_changing_lapse_roots
#print axioms EMClassification.Tod4.actualGraph_same_moving_true_bad_roots_force_the_lapse_of_the_fixed_tilted_limit_to_vanish
