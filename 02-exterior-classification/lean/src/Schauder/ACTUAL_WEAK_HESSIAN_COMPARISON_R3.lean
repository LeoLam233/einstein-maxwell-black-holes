import TOD4_SCHAUDER_ACTUAL_H2_COMPARISON_LIMIT_R2
import TOD4_SCHAUDER_ACTUAL_TRACE_STRONG_LIMIT_R2
import TOD4_SCHAUDER_ACTUAL_NEWTON_SCALAR_L2_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_COMPACT_H2_APPROXIMATION
import TOD4_SCHAUDER_ACTUAL_NEWTON_HOLDER_OPERATOR

/-! The canonical Newton Hessian of true compact Hölder datum
compares to the original compact H² graph Hessian, by limits
of actual smoothness on the same Euclidean geometry. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

set_option maxHeartbeats 1700000 in
theorem actualGraph_actual_weak_Hessian_canonical_Newton_comparison
    (u : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ) (w : Ix3→Ix3→SpaceModel→ℝ)
    (uc : HasCompactSupport u)
    (ui : Integrable u volume) (vi : ∀ j,Integrable (v j) volume)
    (wi : ∀ i j,Integrable (w i j) volume)
    (u₂ : Integrable (fun x=>u x^2) volume) (v₂ : ∀ j,Integrable (fun x=>(v j x)^2) volume)
    (w₂ : ∀ i j,Integrable (fun x=>(w i j x)^2) volume)
    (uv : ∀ j,TestedWeakDerivative volume ⊤ (endUnitAxis j) u (v j))
    (vw : ∀ i j,TestedWeakDerivative volume ⊤ (endUnitAxis i) (v j) (w i j))
    (h : SpaceModel→ℝ) (α C S : ℝ) (hα : 0<α) (hα₁ : α<1)
    (hC : 0≤C) (hS : 0<S) (hh : actualNewtonScalarHolderBound α C h)
    (hs : tsupport h⊆closedBall (0:SpaceModel) S) :
    let P := actualNewtonCompensatedHessian h
    (∀ i j,MemLp (fun x=>P x i j) 2 volume) ∧
    (∫ x,∑ i : Ix3,∑ j : Ix3,(w i j x-P x i j)^2)=
      ∫ x,((∑ i : Ix3,w i i x)-h x)^2 := by
  intro P
  obtain ⟨U,sc,_,_,wL⟩ :=
    actualGraph_compact_H2_same_smooth_approximation u v w uc ui vi wi u₂ v₂ w₂ uv vw
  let r := fun n=>(actualGraphShrinkingKernel n).rOut
  have hr (n : ℕ) : 0<r n := lt_trans (actualGraphShrinkingKernel n).rIn_pos (actualGraphShrinkingKernel n).rIn_lt_rOut
  have hr₁ (n : ℕ) : r n≤1 := by
    change 1/((n:ℝ)+1)≤1
    exact (div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).2 (by norm_num)
  have r₀ : Tendsto r atTop (𝓝 0) := actualGraph_shrinking_kernel_limits.1
  have hc := actualNewton_scalarHolder_continuous h α C hα hh.2
  have hk : HasCompactSupport h := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hs
  let F := fun n=>actualNewtonSmoothDatum h (r n)
  have pack (n : ℕ) := actualNewton_mollifier_true_datum_bounds h hc (r n) S C (hr n) hs hh.1
  have mF (n : ℕ) : MemLp (F n) 2 volume := actualGraph_compact_continuous_memLp_two _
    (pack n).1.continuous (pack n).2.1
  have fh (n : ℕ) : tsupport (F n)⊆closedBall (0:SpaceModel) (S+1) :=
    (pack n).2.2.1.trans (closedBall_subset_closedBall (by linarith only [hr₁ n]))
  have H (n : ℕ) (i j : Ix3) : MemLp (fun x=>graphCoreHessian (graphNewtonConvolution (F n)) x i j) 2 volume :=
    actualNewton_smooth_compact_output_memLp_two (F n) (pack n).1 (pack n).2.1 (S+1) (by positivity) (fh n) i j
  have scL (i j : Ix3) := actualNewton_compactHolder_same_Hessian_strong_L2 h hc α C C S
    hα hα₁ hC hC hS hh.1 hh.2 hs r hr hr₁ r₀ i j
  obtain ⟨D,_,bound⟩ := actualNewton_fixed_support_bounded_Holder_matrix S α hα hα₁
  have PB := bound h C hC hh hs
  have pC (i j : Ix3) : Continuous (fun x=>P x i j) :=
    actualNewton_scalarHolder_continuous _ α (D*C) hα (fun x y=>PB.2 x y i j)
  have pI (i j : Ix3) : MemLp (fun x=>P x i j) 2 volume := by
    let g := fun x=>graphCoreHessian (graphNewtonConvolution (F 0)) x i j
    have G := H 0 i j
    have L : MemLp (fun x=>g x-P x i j) 2 volume :=
      actualGraph_memLp_two_of_integrable_square _ (G.aestronglyMeasurable.sub (pC i j).aestronglyMeasurable)
        ((scL i j).1 0)
    have K : MemLp (fun x=>g x-(g x-P x i j)) 2 volume := G.sub L
    have eq : (fun x=>g x-(g x-P x i j))=(fun x=>P x i j) := by
      funext x
      ring
    rw [←eq]
    exact K
  have aI (i j : Ix3) : MemLp (w i j) 2 volume :=
    actualGraph_memLp_two_of_integrable_square _ (wi i j).aestronglyMeasurable (w₂ i j)
  have aS (n : ℕ) (i j : Ix3) : MemLp (fun x=>graphCoreHessian (U n) x i j) 2 volume :=
    actualGraph_compact_continuous_memLp_two _
      (graphCoreHessian_smooth (U n) (sc n).1 i j).continuous
      (graphCoreHessian_compact (U n) (sc n).2 i j)
  let d := fun x=>∑ i : Ix3,w i i x
  have dt : MemLp d 2 volume := by
    unfold d
    simp only [Fin.sum_univ_three]
    exact ((aI 0 0).add (aI 1 1)).add (aI 2 2)
  have dl (n : ℕ) : MemLp (graphCoreLaplacian (U n)) 2 volume := by
    unfold graphCoreLaplacian
    simp only [Fin.sum_univ_three]
    exact ((aS n 0 0).add (aS n 1 1)).add (aS n 2 2)
  have T := actualGraph_strongL2_true_trace_limit (fun n x=>graphCoreHessian (U n) x)
    (fun x i j=>w i j x) (fun n i=>aS n i i) (fun i=>aI i i) (fun i=>wL i i)
  have gL := actualNewton_fixed_support_source_strong_L2 h hc α C S hα hC hs hh.1 hh.2 r hr hr₁ r₀
  have supW (n : ℕ) : ∃ S₀ : ℝ,0<S₀ ∧ tsupport (graphCoreLaplacian (U n)-F n)⊆closedBall (0:SpaceModel) S₀ := by
    have c : HasCompactSupport (graphCoreLaplacian (U n)) := by
      unfold graphCoreLaplacian
      simp only [Fin.sum_univ_three]
      exact ((graphCoreHessian_compact (U n) (sc n).2 0 0).add
        (graphCoreHessian_compact (U n) (sc n).2 1 1)).add
        (graphCoreHessian_compact (U n) (sc n).2 2 2)
    obtain ⟨R,hy⟩ := (c.sub (pack n).2.1).isCompact.isBounded.subset_closedBall (0:SpaceModel)
    exact ⟨max 1 R,lt_of_lt_of_le zero_lt_one (le_max_left _ _),hy.trans (closedBall_subset_closedBall (le_max_right _ _))⟩
  choose WRadius Wpos Wsupport using supW
  refine ⟨pI,?_⟩
  exact actualGraph_H2_compensated_comparison_energy_limit U F (fun n=>(sc n).1) (fun n=>(sc n).2)
    (fun n=>(pack n).1) (fun n=>(pack n).2.1) WRadius Wpos Wsupport (fun x i j=>w i j x) P d h
    aI pI aS H dt (actualGraph_compact_continuous_memLp_two h hc hk) dl mF wL
    (fun i j=>(scL i j).2) T gL

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_actual_weak_Hessian_canonical_Newton_comparison
