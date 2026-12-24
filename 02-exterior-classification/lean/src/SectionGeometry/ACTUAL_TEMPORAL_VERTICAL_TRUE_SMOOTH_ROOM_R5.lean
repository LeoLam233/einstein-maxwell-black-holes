import TOD4_S1_ACTUAL_TEMPORAL_VERTICAL_JOINT_SMOOTH_FROM_CLOCK_R6
import TOD4_S1_ACTUAL_TEMPORAL_OBSERVER_JOINT_SHORT_FLOW
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- Native smooth short flow on the original coordinate room. The
compact cutoff serves the fixed-box analysis only; velocities on
the whole returned room use exactly the initial physical field. -/
theorem actualS1_native_temporal_observer_true_smooth_short_flow
    (F : SpaceTimeModel→SpaceTimeModel) (q : SpaceTimeModel) (O : Set SpaceTimeModel)
    (Oo : IsOpen O) (qO : q∈O) (Fs : ContDiffOn ℝ ∞ F O) :
    ∃ W : Set (SpaceTimeModel×ℝ),IsOpen W ∧ (q,0)∈W ∧
    ∃ Φ : SpaceTimeModel×ℝ→SpaceTimeModel,ContDiffOn ℝ ∞ Φ W ∧
      (∀ x,(x,0)∈W→Φ (x,0)=x) ∧
      ∀ z∈W,Φ z∈O ∧ HasDerivAt (fun t=>Φ (z.1,t)) (F (Φ z)) z.2 := by
  obtain ⟨r,r0,RC⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Oo.mem_nhds qO)
  let b : ContDiffBump q := ⟨r/2,r,half_pos r0,half_lt_self r0⟩
  let G : SpaceTimeModel→SpaceTimeModel := fun x=>b x • F x
  have Gs : ContDiff ℝ ∞ G := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases X : x∈O
    · exact b.contDiff.contDiffAt.smul (Fs.contDiffAt (Oo.mem_nhds X))
    · have K : x∉closedBall q r := fun X'=>X (RC X')
      apply (contDiffAt_const (c := (0 : SpaceTimeModel))).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.eventually_mem K] with y Y
      have H : b.rOut≤dist y q := le_of_lt (lt_of_not_ge (fun h=>Y (mem_closedBall.mpr h)))
      change b y • F y=0
      rw [b.zero_of_le_dist H,zero_smul]
  let V := closedBall q b.rIn
  have Vn : V∈𝓝 q := closedBall_mem_nhds q b.rIn_pos
  have Check (x : SpaceTimeModel) (X : x∈V) : x∈O ∧ G x=F x := by
    refine ⟨RC (closedBall_subset_closedBall b.rIn_lt_rOut.le X),?_⟩
    change b x • F x=F x
    rw [b.one_of_mem_closedBall X,one_smul]
  obtain ⟨ρ,ρ0,τ,τ0,Φ,_,H⟩ :=
    actualS1_written_temporal_observer_joint_short_flow G q
      (Gs.contDiffAt.of_le (by simp)) V Vn
  obtain ⟨W,Wo,Wq,Hsub,S⟩ := actualS1_true_vertical_flow_joint_smooth_from_actual_arcs
    G Gs q (ball q ρ) isOpen_ball (mem_ball_self ρ0) τ τ0 Φ
    (fun x X=>(H x X).1) (fun x X t T=>((H x X).2 t T).2)
  refine ⟨W,Wo,Wq,Φ,S,fun x X=>(H x (Hsub X).1).1,?_⟩
  intro z Z
  have Wz := Hsub Z
  have Q := (H z.1 Wz.1).2 z.2 Wz.2
  have E := Check _ Q.1
  exact ⟨E.1,E.2 ▸ Q.2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_native_temporal_observer_true_smooth_short_flow
