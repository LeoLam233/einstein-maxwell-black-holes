import TOD4_GRAPH_ACTUAL_OUTER_SMALL_HEIGHT_TRUE_SECANT_R2
import TOD4_SCHAUDER_ACTUAL_HOLDER_SCALAR_ARITHMETIC_R2

/-! The actual zero-to-height slope integration preserves the
common Hölder modulus of the same physical principal slots.
The probability measure is the actual unit interval of slopes. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix
open scoped Topology BigOperators ContDiff ENNReal Interval
noncomputable section

theorem actualGraph_outer_same_true_secant_preserves_uniform_Holder
    (F : Ix3→SpaceModel×SpaceModel→ℝ) (p : SpaceModel→SpaceModel)
    (U : Set SpaceModel) (α C : ℝ) (i j : Ix3)
    (I : ∀ x∈U,IntervalIntegrable (fun s=>fderiv ℝ (F i) (x,s • p x) (0,endUnitAxis j))
      volume 0 1)
    (H : ∀ s∈Icc (0:ℝ) 1,ActualGraphLocalScalarHolderBound U α C
      (fun x=>fderiv ℝ (F i) (x,s • p x) (0,endUnitAxis j))) :
    ActualGraphLocalScalarHolderBound U α C
      (fun x=>actualGraphOuterSlopeSecantMatrix F p x i j) := by
  let μ := graphUnitIntervalMeasure
  let _ : IsProbabilityMeasure μ := graphUnitIntervalMeasure_probability
  let G := fun (x : SpaceModel) (s : ℝ)=>fderiv ℝ (F i) (x,s • p x) (0,endUnitAxis j)
  have read (x : SpaceModel) : actualGraphOuterSlopeSecantMatrix F p x i j=∫ s,G x s ∂μ := by
    unfold actualGraphOuterSlopeSecantMatrix
    exact intervalIntegral.integral_of_le zero_le_one
  have ii (x : SpaceModel) (X : x∈U) : Integrable (G x) μ := (I x X).1
  have ae : ∀ᵐ s ∂μ,s∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  refine ⟨?_,?_⟩
  · intro x X
    change |actualGraphOuterSlopeSecantMatrix F p x i j|≤C
    rw [read]
    have b : ∀ᵐ s ∂μ,|G x s|≤C := ae.mono (fun s Z=>(H s (Ioc_subset_Icc_self Z)).1 x X)
    have c := integral_mono_ae (ii x X).abs (integrable_const C) b
    have d := norm_integral_le_integral_norm (μ:=μ) (G x)
    have e : (∫ _ : ℝ,C ∂μ)=C := by simp
    rw [e] at c
    exact (by simpa only [Real.norm_eq_abs] using d : |∫ s,G x s ∂μ|≤∫ s,|G x s| ∂μ).trans c
  · intro x X y Y
    change |actualGraphOuterSlopeSecantMatrix F p x i j-actualGraphOuterSlopeSecantMatrix F p y i j|≤C*‖x-y‖^α
    rw [read,read,←integral_sub (ii x X) (ii y Y)]
    let v := fun s=>G x s-G y s
    let M := C*‖x-y‖^α
    have b : ∀ᵐ s ∂μ,|v s|≤M :=
      ae.mono (fun s Z=>(H s (Ioc_subset_Icc_self Z)).2 x X y Y)
    have c := integral_mono_ae ((ii x X).sub (ii y Y)).abs (integrable_const M) b
    have d := norm_integral_le_integral_norm (μ:=μ) v
    have e : (∫ _ : ℝ,M ∂μ)=M := by simp
    rw [e] at c
    exact (by simpa only [Real.norm_eq_abs] using d : |∫ s,v s ∂μ|≤∫ s,|v s| ∂μ).trans c

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_outer_same_true_secant_preserves_uniform_Holder