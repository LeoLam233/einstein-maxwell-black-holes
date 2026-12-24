import TOD4_GRAPH_ACTUAL_TRUE_NATIVE_H_K_RECHART

/-! Coordinate-invariant maximality for the original covariant
second fundamental form. The record consumed by actual Jacobi
uses the component sum, while geometric transport uses trace. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

def actualGraphImmersionMaximalGauge
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (x : SpaceModel) : ℝ :=
  ∑ i : Ix3,∑ k : Ix3,((actualGraphImmersionNativeH G j x)⁻¹) i k*
    actualGraphImmersionNativeK G j n x i k

theorem actualGraph_same_maximal_gauge_is_induced_shape_trace
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (x : SpaceModel)
    (Gx : MetricConnectionAt G (j x)) (jC : ContDiffAt ℝ 2 j x) :
    actualGraphImmersionMaximalGauge G j n x=
      (((actualGraphImmersionNativeH G j x)⁻¹)*actualGraphImmersionNativeK G j n x).trace := by
  have S (i k : Ix3) : actualGraphImmersionNativeK G j n x i k=
      actualGraphImmersionNativeK G j n x k i := by
    exact actualGraph_immersion_same_shape_symmetry G j n x (endUnitAxis i) (endUnitAxis k) Gx jC
  simp only [actualGraphImmersionMaximalGauge,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun k _=>?_))
  rw [S i k]
  
theorem actualGraph_same_true_maximal_condition_under_spatial_rechart
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (F : SpaceModel→SpaceModel) (x : SpaceModel)
    (Gx : MetricConnectionAt G (j (F x))) (jC : ContDiffAt ℝ 2 j (F x)) (FC : ContDiffAt ℝ 2 F x)
    (near : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ F y ∧ DifferentiableAt ℝ j (F y))
    (orth : ∀ a,chartB G (j (F x)) (n (F x)) (fderiv ℝ j (F x) a)=0)
    (h₀ : (actualGraphImmersionNativeH G j (F x)).det≠0)
    (j₀ : (actualSpatialJacobian F x).det≠0) :
    actualGraphImmersionMaximalGauge G (j∘F) (n∘F) x=actualGraphImmersionMaximalGauge G j n (F x) := by
  rw [actualGraph_same_maximal_gauge_is_induced_shape_trace G (j∘F) (n∘F) x Gx (jC.comp x FC),
    actualGraph_same_maximal_gauge_is_induced_shape_trace G j n (F x) Gx jC]
  exact (actualGraph_same_physical_maximal_trace_and_Jacobi_potential_rechart G j n F x
    jC FC near orth (isUnit_iff_ne_zero.mpr h₀) (isUnit_iff_ne_zero.mpr j₀)).1

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_maximal_gauge_is_induced_shape_trace
#print axioms EMClassification.Tod4.actualGraph_same_true_maximal_condition_under_spatial_rechart
