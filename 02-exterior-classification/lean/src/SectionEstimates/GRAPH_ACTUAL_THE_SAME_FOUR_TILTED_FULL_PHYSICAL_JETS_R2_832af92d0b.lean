import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_TILTED_EXHAUSTION_HAS_A_C1_SUBSEQUENCE_FROM_ONLY_FOUR_TRUE_HOLDER_SLOTS
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_CARRIER_SAME_FIRST_SECOND_READS_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_AXIS_SMOOTH_RECOMPOSE_R2
import TOD4_GRAPH_ACTUAL_VERTICAL_APPENDIX_FULL_JET_R4

namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open Tod3.SpinWeak
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 3700000 in
/-- Height and the three actual derivatives converge along the
same subsequence of the same written graph family. The
closed-chart limit produces a genuine C¹ height and its whole
physical nonlinear jet at every point of the original open
interior, without selecting a new subsequence for any slot. -/
theorem actualGraph_same_tilted_four_slots_give_one_actual_C1_height_and_true_moving_jet_convergence
    (S : Set SpaceModel) (Sc : IsCompact S) (O : Opens SpaceModel) (SO : S⊆O)
    (α C : ℝ) (α₀ : 0<α) (C₀ : 0≤C)
    (u : ℕ→SpaceModel→ℝ) (uC : ∀ n,ContDiffOn ℝ 1 (u n) O)
    (hu : ∀ n,ActualGraphLocalScalarHolderBound S α C (u n))
    (hD : ∀ n i,ActualGraphLocalScalarHolderBound S α C (chartDirectional (endUnitAxis i) (u n))) :
    ∃ (r : ℕ→ℕ) (w : SpaceModel→ℝ),StrictMono r∧ContDiffOn ℝ 1 w (interior S)∧
      ∀ x∈interior S,Tendsto (fun n=>actualGraphFullJetDisplay (u (r n)) x) atTop
        (𝓝 (actualGraphFullJetDisplay w x)) := by
  obtain ⟨r,v,dv,rr,uL,dL,der⟩ :=
    actualGraph_the_same_four_original_tilted_holder_slots_extract_one_C1_limit_and_its_true_exhaustion_subsequence
      S Sc O SO α C α₀ C₀ u uC hu hD
  let w := actualFillingHolderWriteValue α v
  let dw := fun i=>actualFillingHolderWriteValue α (dv i)
  let I : Opens SpaceModel := ⟨interior S,isOpen_interior⟩
  have ax (x : SpaceModel) (X : x∈I) (i : Ix3) :
      (fderiv ℝ w x) (endUnitAxis i)=dw i x := by
    rw [(der x X).fderiv]
    exact actualFilling_closed_jet_assembled_axis_evaluation (fun y i=>dw i y) x i
  have wc : ContDiffOn ℝ 1 w I := by
    rw [show (1:WithTop ENat)=0+1 by simp]
    apply actualGraph_recompose_all_axes_local_regular I w 0 (by decide)
      (fun x X=>(der x X).differentiableAt.differentiableWithinAt)
    intro i
    exact (contDiffOn_zero.mpr ((actualFilling_holder_written_scalar_continuous_on_core α (dv i)).mono
      interior_subset)).congr (fun x X=>ax x X i)
  refine ⟨r,w,rr,wc,?_⟩
  intro x X
  let y : S := ⟨x,interior_subset X⟩
  have wY : w x=v.val.1 y := by
    change actualFillingHolderWriteValue α v x=_
    rw [actualFillingHolderWriteValue,dite_eq_left y.property]
  have sY (i : Ix3) : dw i x=(dv i).val.1 y := by
    change actualFillingHolderWriteValue α (dv i) x=_
    rw [actualFillingHolderWriteValue,dite_eq_left y.property]
  have H : Tendsto (fun n=>u (r n) x) atTop (𝓝 (w x)) := by
    rw [wY]
    exact uL y
  let J := fun n=>actualGraphFullJetDisplay (u (r n)) x
  let J₀ := actualGraphFullJetDisplay w x
  have cops (i : Ix3) : Tendsto (fun n=>(J n).2.2 i) atTop (𝓝 (J₀.2.2 i)) := by
    have d' := dL i y
    change Tendsto (fun n=>(fderiv ℝ (u (r n)) x) (endUnitAxis i)) atTop (𝓝 ((dv i).val.1 y)) at d'
    simpa only [J,J₀,actualGraph_same_regraph_actual_slope_in_Appendix_axis,ax x X i,sY i] using d'
  have spatial : Tendsto (fun n=>(J n).2.2) atTop (𝓝 J₀.2.2) := by
    have P := tendsto_pi_nhds.mpr cops
    exact (PiLp.continuous_toLp 2 (fun _ : Ix3=>ℝ)).continuousAt.tendsto.comp P
  exact tendsto_const_nhds.prodMk_nhds (H.prodMk_nhds spatial)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_same_tilted_four_slots_give_one_actual_C1_height_and_true_moving_jet_convergence
