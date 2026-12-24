import integration_tod3.SpinActualDoublePiecewiseBulkExhaustion

/-! The paired scalar inequality is positive only after folding the
two spin energies onto the original half. On the copy alone the
unpaired scalar-curvature term need not be nonnegative. This exact
identity is before monotone exhaustion, with the seams null and
with the same reflection-invariant physical cutoff. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak RestHarmonic SwitchedFlux SpinRigidity
open scoped Topology ContDiff BigOperators NNReal Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000

theorem actual_double_two_halves_restrict_sum_of_same_volume
    {M : Type*} [MeasurableSpace M] (μ : Measure M) {W W' : Set M}
    (_m : MeasurableSet W) (m' : MeasurableSet W') (disj : Disjoint W W')
    (full : ∀ᵐ x ∂μ,x∈W∪W') :
    μ.restrict W+μ.restrict W'=μ := by
  have R : μ.restrict (W∪W')=μ :=
    (Measure.restrict_congr_set (show (W∪W')=ᵐ[μ](univ : Set M) from
      full.mono fun x hx=>propext ⟨fun _=>mem_univ x,fun _=>hx⟩)).trans Measure.restrict_univ
  ext S hS
  have d : Disjoint (S∩W) (S∩W') := disj.mono inter_subset_right inter_subset_right
  rw [Measure.add_apply,Measure.restrict_apply hS,Measure.restrict_apply hS]
  calc
    μ (S∩W)+μ (S∩W')=μ ((S∩W)∪(S∩W')) := (measure_union d (hS.inter m')).symm
    _=(μ.restrict (W∪W')) S := by rw [Measure.restrict_apply hS,inter_union_distrib_left]
    _=μ S := congrArg (fun ν : Measure M=>ν S) R

theorem actual_double_folded_cutoff_integral_same_pair
    {M : Type*} [MeasurableSpace M] (μ : Measure M) (W W' : Set M)
    (m : MeasurableSet W) (H : μ.restrict W+μ.restrict W'=μ)
    (ρ : M→M) (mp : MeasurePreserving ρ (μ.restrict W) (μ.restrict W'))
    (b c : M→ℝ)
    (even : ∀ x∈W,c (ρ x)=c x) (I : Integrable (fun x=>c x*b x) μ) :
    IntegrableOn (fun x=>c x*(b x+b (ρ x))) W μ ∧
    (∫ x in W,c x*(b x+b (ρ x)) ∂μ)=∫ x,c x*b x ∂μ := by
  let f := fun x=>c x*b x
  have I₁ : Integrable f (μ.restrict W) := I.mono_measure Measure.restrict_le_self
  have I₂ : Integrable f (μ.restrict W') := I.mono_measure Measure.restrict_le_self
  have J : Integrable f (Measure.map ρ (μ.restrict W)) := mp.map_eq.symm ▸ I₂
  have mp' : AEMeasurable ρ (μ.restrict W) := mp.measurable.aemeasurable
  have Ic : Integrable (f ∘ ρ) (μ.restrict W) := (integrable_map_measure J.aestronglyMeasurable mp').mp J
  have A : (fun x=>f x+(f ∘ ρ) x)=ᵐ[μ.restrict W](fun x=>c x*(b x+b (ρ x))) := by
    filter_upwards [ae_restrict_mem m] with x hx
    simp only [f,Function.comp_apply,even x hx,mul_add]
  refine ⟨(I₁.add Ic).congr A,?_⟩
  change (∫ x,c x*(b x+b (ρ x)) ∂μ.restrict W)=∫ x,f x ∂μ
  rw [←integral_congr_ae A,integral_add I₁ Ic]
  change (∫ x,f x ∂μ.restrict W)+(∫ x,f (ρ x) ∂μ.restrict W)=∫ x,f x ∂μ
  rw [←integral_map mp' J.aestronglyMeasurable,mp.map_eq,←integral_add_measure I₁ I₂,H]

theorem actual_double_copy_half_transport_reads_original_same_integral
    {M : Type*} [MeasurableSpace M] (μ : Measure M) (W W' : Set M)
    (ρ : M→M) (mp : MeasurePreserving ρ (μ.restrict W) (μ.restrict W'))
    (r : M→ℝ) (I : IntegrableOn r W' μ) :
    IntegrableOn (r ∘ ρ) W μ ∧ (∫ x in W,r (ρ x) ∂μ)=∫ x in W',r x ∂μ := by
  have J : Integrable r (Measure.map ρ (μ.restrict W)) := mp.map_eq.symm ▸ I
  have m : AEMeasurable ρ (μ.restrict W) := mp.measurable.aemeasurable
  exact ⟨(integrable_map_measure J.aestronglyMeasurable m).mp J,
    (integral_map m J.aestronglyMeasurable).symm.trans (by rw [mp.map_eq])⟩

#print axioms actual_double_two_halves_restrict_sum_of_same_volume
#print axioms actual_double_folded_cutoff_integral_same_pair
#print axioms actual_double_copy_half_transport_reads_original_same_integral
end
end EMClassification.Tod3.SpinEnd