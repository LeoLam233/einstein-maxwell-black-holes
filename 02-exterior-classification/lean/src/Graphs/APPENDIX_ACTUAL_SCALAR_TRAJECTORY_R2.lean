import TOD4_GRAPH_APPENDIX_ACTUAL_FINITE_UNIFORM_L2
import TOD4_SCHAUDER_ACTUAL_TRACE_STRONG_LIMIT_R2

/-! A reusable finite scalar chain budget in the actual common
measure. Products use uniform coefficient convergence and the
true strong L² convergence of the same weak derivative. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

structure ActualGraphScalarL2Trajectory {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (u : ℕ→X→ℝ) (U : X→ℝ) : Prop where
  sequence : ∀ n,MemLp (u n) 2 μ
  limit : MemLp U 2 μ
  strong : Tendsto (fun n=>∫ x,(u n x-U x)^2 ∂μ) atTop (𝓝 0)

theorem ActualGraphScalarL2Trajectory.add
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v : ℕ→X→ℝ} {U V : X→ℝ}
    (a : ActualGraphScalarL2Trajectory μ u U) (b : ActualGraphScalarL2Trajectory μ v V) :
    ActualGraphScalarL2Trajectory μ (fun n x=>u n x+v n x) (fun x=>U x+V x) :=
  ⟨fun n=>(a.sequence n).add (b.sequence n),a.limit.add b.limit,
    actualGraph_strongL2_add_same_measure u v U V a.sequence b.sequence a.limit b.limit a.strong b.strong⟩

theorem ActualGraphScalarL2Trajectory.product_uniformOn
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (S : Set X) (hS : MeasurableSet S)
    (a : ℕ→X→ℝ) (A : X→ℝ) {u : ℕ→X→ℝ} {U : X→ℝ}
    (V : ActualGraphScalarL2Trajectory (μ.restrict S) u U)
    (ma : ∀ n,AEStronglyMeasurable (a n) (μ.restrict S))
    (mA : AEStronglyMeasurable A (μ.restrict S))
    (C : ℝ) (hC : 0≤C) (q : TendstoUniformlyOn a A atTop S)
    (ab : ∀ n x,x∈S→|a n x|≤C) (Ab : ∀ x∈S,|A x|≤C) :
    ActualGraphScalarL2Trajectory (μ.restrict S) (fun n x=>a n x*u n x) (fun x=>A x*U x) := by
  have aL (n : ℕ) : MemLp (fun x=>a n x*u n x) 2 (μ.restrict S) := by
    apply (V.sequence n).of_le_mul ((ma n).mul (V.sequence n).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem hS] with x hx
    change ‖a n x*u n x‖≤C*‖u n x‖
    rw [norm_mul,Real.norm_eq_abs (a n x)]
    exact mul_le_mul_of_nonneg_right (ab n x hx) (norm_nonneg _)
  have AL : MemLp (fun x=>A x*U x) 2 (μ.restrict S) := by
    apply V.limit.of_le_mul (mA.mul V.limit.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem hS] with x hx
    change ‖A x*U x‖≤C*‖U x‖
    rw [norm_mul,Real.norm_eq_abs (A x)]
    exact mul_le_mul_of_nonneg_right (Ab x hx) (norm_nonneg _)
  exact ⟨aL,AL,actualGraph_uniformOn_multiplier_same_L2 S hS a u A U ma mA V.sequence V.limit C hC q ab Ab V.strong⟩

theorem actualGraph_scalar_trajectory_of_uniformOn_finite
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (S : Set X) (hS : MeasurableSet S)
    (fin : μ S<⊤) (a : ℕ→X→ℝ) (A : X→ℝ)
    (ma : ∀ n,AEStronglyMeasurable (a n) (μ.restrict S))
    (mA : AEStronglyMeasurable A (μ.restrict S))
    (C : ℝ) (hC : 0≤C) (U : TendstoUniformlyOn a A atTop S)
    (ab : ∀ n x,x∈S→|a n x|≤C) (Ab : ∀ x∈S,|A x|≤C) :
    ActualGraphScalarL2Trajectory (μ.restrict S) a A := by
  let _ : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using fin⟩
  refine ⟨?_,?_,actualGraph_finite_restricted_uniformOn_strongL2 S hS fin a A ma mA C hC U ab Ab⟩
  · intro n
    exact MemLp.of_bound (ma n) C ((ae_restrict_mem hS).mono (fun x hx=>by
      simpa only [Real.norm_eq_abs] using ab n x hx))
  · exact MemLp.of_bound mA C ((ae_restrict_mem hS).mono (fun x hx=>by
      simpa only [Real.norm_eq_abs] using Ab x hx))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualGraphScalarL2Trajectory.add
#print axioms EMClassification.Tod4.ActualGraphScalarL2Trajectory.product_uniformOn
#print axioms EMClassification.Tod4.actualGraph_scalar_trajectory_of_uniformOn_finite
