import TOD4_GRAPH_ACTUAL_NEWTON_HOLDER_DIVERGENCE_FIELD_R5
import TOD4_SCHAUDER_ACTUAL_CUTOFF_THREE_HOLDER_R2
import TOD4_SCHAUDER_ACTUAL_HOLDER_SCALAR_ARITHMETIC_R2

/-! An actual local Hölder scalar is turned into an actual
coordinate divergence on a fixed smaller ball. The scalar is
only cut outside the ball, and need not be differentiable at
any point. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 1300000 in
theorem actualGraph_local_Holder_scalar_has_C1_Holder_divergence
    (g : SpaceModel→ℝ) (z : SpaceModel) (d α C : ℝ) (d₀ : 0<d)
    (α₀ : 0<α) (α₁ : α<1) (C₀ : 0≤C)
    (gH : ActualGraphLocalScalarHolderBound (closedBall z (2*d)) α C g) :
    ∃ V : Ix3→SpaceModel→ℝ,
      (∀ i,ContDiff ℝ 1 (V i)) ∧
      (∀ x∈closedBall z d,(∑ i : Ix3,graphDir (endUnitAxis i) (V i) x)=g x) ∧
      ∃ B≥0,actualNewtonHolderMatrixBound α B (fun x i j=>graphDir (endUnitAxis i) (V j) x) := by
  let b : ContDiffBump z := ⟨d,3*d/2,d₀,by linarith only [d₀]⟩
  let χ : SpaceModel→ℝ := b
  have bcompact : tsupport χ⊆closedBall z (2*d) := by
    change tsupport (b : SpaceModel→ℝ)⊆closedBall z (2*d)
    rw [b.tsupport_eq]
    apply closedBall_subset_closedBall
    change 3*d/2≤2*d
    linarith only [d₀]
  have zout (x : SpaceModel) (hx : x∉closedBall z (2*d)) : χ x=0 :=
    image_eq_zero_of_notMem_tsupport (fun h=>hx (bcompact h))
  obtain ⟨K,K₀,χH⟩ := actualGraph_smooth_compact_Holder_price χ (b.contDiff (n:=1)) b.hasCompactSupport
    α α₀ α₁.le
  let f := fun x=>χ x*g x
  obtain ⟨D,D₀,fH⟩ := actualGraph_cut_local_scalarHolder_exists_price (closedBall z (2*d)) α K C K₀ C₀ χ g zout χH gH
  let S := ‖z‖+2*d
  have fs : tsupport f⊆closedBall (0:SpaceModel) S := by
    have bsub : Function.support f⊆closedBall z (2*d) := by
      intro x hx
      by_contra h
      exact hx (by dsimp [f]; rw [zout x h,zero_mul])
    have B : tsupport f⊆closedBall z (2*d) := closure_minimal bsub isClosed_closedBall
    intro x hx
    have s := dist_triangle x z (0:SpaceModel)
    have t := mem_closedBall.mp (B hx)
    rw [dist_zero_right,dist_zero_right] at s
    apply mem_closedBall.mpr
    rw [dist_zero_right]
    exact s.trans (by dsimp [S]; linarith only [t])
  obtain ⟨vc,_,trace,price⟩ := actualGraph_same_compact_Holder_newton_divergence_field f S α D
    (by dsimp [S]; positivity) α₀ α₁ D₀ fH fs
  refine ⟨actualGraphNewtonDivergenceField f,vc,?_,price⟩
  intro x hx
  rw [trace x]
  have e : χ x=1 := b.one_of_mem_closedBall hx
  dsimp only [f]
  rw [e,one_mul]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_local_Holder_scalar_has_C1_Holder_divergence
