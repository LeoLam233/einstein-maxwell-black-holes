import C30RTod5TheTrueMeasuredUnitSquareSuppliesItsOwnBoundedLocalizationAndReturnInBothPhysicalL2NormsR2
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ENNReal BigOperators
noncomputable section
set_option autoImplicit false

private theorem c30rTod5_scalar_cutoff_memLp {X:Type*} [MeasurableSpace X] (μ:Measure X)
    (χ:X→ℝ) (χm:Measurable χ) (χb:∀ x,χ x∈Icc (0:ℝ) 1) (u:Lp ℝ 2 μ) :
    MemLp (fun x=>χ x*u x) 2 μ :=
  (Lp.memLp u).of_le (χm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (Eventually.of_forall fun x=>by
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg (χb x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (χb x).2)

private def c30rTod5_scalarCutoff {X:Type*} [MeasurableSpace X] (μ:Measure X)
    (χ:X→ℝ) (χm:Measurable χ) (χb:∀ x,χ x∈Icc (0:ℝ) 1) (u:Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (c30rTod5_scalar_cutoff_memLp μ χ χm χb u).toLp (fun x=>χ x*u x)

private theorem c30rTod5_scalar_cutoff_has_its_literal_value {X:Type*} [MeasurableSpace X] (μ:Measure X)
    (χ:X→ℝ) (χm:Measurable χ) (χb:∀ x,χ x∈Icc (0:ℝ) 1) (u:Lp ℝ 2 μ) :
    (c30rTod5_scalarCutoff μ χ χm χb u:X→ℝ)=ᵐ[μ] fun x=>χ x*u x :=
  (c30rTod5_scalar_cutoff_memLp μ χ χm χb u).coeFn_toLp

private theorem c30rTod5_scalar_cutoff_does_not_increase_its_true_L2_norm {X:Type*} [MeasurableSpace X]
    (μ:Measure X) (χ:X→ℝ) (χm:Measurable χ) (χb:∀ x,χ x∈Icc (0:ℝ) 1) (u:Lp ℝ 2 μ) :
    ‖c30rTod5_scalarCutoff μ χ χm χb u‖≤‖u‖ := by
  rw [Lp.norm_def,Lp.norm_def,
    eLpNorm_congr_ae (c30rTod5_scalar_cutoff_has_its_literal_value μ χ χm χb u)]
  exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_ne_top
    (eLpNorm_mono_ae (χm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) (Eventually.of_forall (fun x=>by
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg (χb x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (χb x).2)))

private theorem c30rTod5_true_finite_L2_sum_has_its_native_pointwise_representative
    {X J:Type*} [MeasurableSpace X] (μ:Measure X) (s:Finset J) (f:J→Lp ℝ 2 μ) :
    ((∑ i∈s,f i):Lp ℝ 2 μ)=ᵐ[μ] fun x=>∑ i∈s,f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change ((0:Lp ℝ 2 μ):X→ℝ)=ᵐ[μ](0:X→ℝ)
    exact Lp.coeFn_zero ℝ (2:ℝ≥0∞) μ
  | @insert i s ni ih =>
    simp only [Finset.sum_insert ni]
    filter_upwards [Lp.coeFn_add (f i) (∑ j∈s,f j),ih] with x h u
    exact h.trans (congrArg (fun v:ℝ=>f i x+v) u)

/-- The actual partition of the original measured angular carrier is
also the exact partition in its L² Hilbert space. In each true unit
chart the same multipliers read the actual original scalar times the
same smooth cutoff. The finite sum of their real coordinate returns
is the original scalar, not an abstract partition of a different
Hilbert space. -/
theorem c30rTod5_the_actual_finite_partition_of_one_measured_angle_carrier_has_its_exact_original_L2_patch_and_bounded_local_reads
    {X I:Type*} [MeasurableSpace X] [Fintype I] (μ:Measure X)
    (V:I→Set X) (Vm:∀ i,MeasurableSet (V i))
    (q:I→X→ℝ×ℝ) (b:I→ℝ×ℝ→X)
    (back:∀ i,∀ x∈V i,b i (q i x)=x)
    (χ:I→X→ℝ) (χm:∀ i,Measurable (χ i)) (χb:∀ i x,χ i x∈Icc (0:ℝ) 1)
    (support:∀ i x,x∉V i→χ i x=0)
    (one:∀ x,∑ i,χ i x=1) :
    let ν:=actualNHScreenSquareMeasure 0 0
    (∀ i,Measure.QuasiMeasurePreserving (q i) (μ.restrict (V i)) ν) →
    (∀ i,Measure.QuasiMeasurePreserving (b i) ν (μ.restrict (V i))) →
    (inMap : I→Lp ℝ 2 μ→L[ℝ]Lp ℝ 2 ν) →
    (outMap : I→Lp ℝ 2 ν→L[ℝ]Lp ℝ 2 μ) →
    (∀ i u,(inMap i u:ℝ×ℝ→ℝ)=ᵐ[ν] fun z=>u (b i z)) →
    (∀ i w,(outMap i w:X→ℝ)=ᵐ[μ] (V i).indicator (fun x=>w (q i x))) →
    ∃ loc:I→Lp ℝ 2 μ→Lp ℝ 2 ν,
      (∀ i u,(loc i u:ℝ×ℝ→ℝ)=ᵐ[ν] (fun z=>χ i (b i z)*u (b i z))) ∧
      (∀ i u,‖loc i u‖≤‖inMap i‖*‖u‖) ∧
      (∀ u,∑ i,outMap i (loc i u)=u) := by
  classical
  intro ν qp bp inMap outMap inVal outVal
  let w (i:I) (u:Lp ℝ 2 μ) := c30rTod5_scalarCutoff μ (χ i) (χm i) (χb i) u
  let loc (i:I) (u:Lp ℝ 2 μ) := inMap i (w i u)
  have rv(i:I) (u:Lp ℝ 2 μ) : (loc i u:ℝ×ℝ→ℝ)=ᵐ[ν] fun z=>χ i (b i z)*u (b i z) := by
    have ae := c30rTod5_scalar_cutoff_has_its_literal_value μ (χ i) (χm i) (χb i) u
    have small : (w i u:X→ℝ)=ᵐ[μ.restrict (V i)] (fun x=>χ i x*u x) :=
      (show μ.restrict (V i) ≪ μ from Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_eq ae
    exact (inVal i (w i u)).trans ((bp i).ae_eq_comp small)
  have ret (i:I) (u:Lp ℝ 2 μ) :
      (outMap i (loc i u):X→ℝ)=ᵐ[μ] (fun x=>χ i x*u x) := by
    have readV := (qp i).ae_eq_comp (rv i u)
    have all : ∀ᵐ x ∂μ,x∈V i→loc i u (q i x)=χ i (b i (q i x))*u (b i (q i x)) :=
      (ae_restrict_iff' (Vm i)).mp readV
    filter_upwards [outVal i (loc i u),all] with x out X
    rw [out]
    by_cases H:x∈V i
    · rw [indicator_of_mem H,X H,back i x H]
    · rw [indicator_of_notMem H,support i x H,zero_mul]
  refine ⟨loc,rv,fun i u=>?_,fun u=>?_⟩
  · exact ((inMap i).le_opNorm (w i u)).trans
      (mul_le_mul_of_nonneg_left (c30rTod5_scalar_cutoff_does_not_increase_its_true_L2_norm μ (χ i) (χm i) (χb i) u)
        (norm_nonneg _))
  · apply Lp.ext
    have ae0 := c30rTod5_true_finite_L2_sum_has_its_native_pointwise_representative μ Finset.univ
      (fun i=>outMap i (loc i u))
    have ae1 : ∀ᵐ x ∂μ,∀ i,(outMap i (loc i u):X→ℝ) x=χ i x*u x :=
      ae_all_iff.mpr (fun i=>ret i u)
    filter_upwards [ae0,ae1] with x a h
    change ((∑ i,outMap i (loc i u)):Lp ℝ 2 μ) x=u x
    rw [a]
    simp only [h]
    rw [←Finset.sum_mul,one,one_mul]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_finite_partition_of_one_measured_angle_carrier_has_its_exact_original_L2_patch_and_bounded_local_reads
