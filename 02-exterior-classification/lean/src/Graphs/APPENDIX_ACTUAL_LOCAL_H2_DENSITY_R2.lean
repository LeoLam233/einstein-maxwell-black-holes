import TOD4_GRAPH_APPENDIX_ACTUAL_SMOOTH_TEST_AE_READ
import integration_tod3.SpinActualPeriodCellPoincare

/-! The flux divergence and the original right side cannot have
two different a.e. densities on the original graph chart.
Use cutoff by the *same* open chart only in the proof. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_local_test_density_identification
    (Ω : Opens SpaceModel) (a b : SpaceModel→ℝ)
    (Ia : IntegrableOn a Ω volume) (Ib : IntegrableOn b Ω volume)
    (t : ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ →
      (∫ x,φ x*a x)=(∫ x,φ x*b x)) :
    a=ᵐ[(volume : Measure SpaceModel).restrict Ω] b := by
  let U := (Ω : Set SpaceModel)
  let a' := U.indicator a
  let b' := U.indicator b
  let h := a'-b'
  have aI : Integrable a' volume := (integrable_indicator_iff Ω.isOpen.measurableSet).2 Ia
  have bI : Integrable b' volume := (integrable_indicator_iff Ω.isOpen.measurableSet).2 Ib
  have hI : Integrable h volume := aI.sub bI
  have tst (φ : SpaceModel→ℝ) (p : SmoothLocalTest Ω φ) : (∫ x,φ x*h x)=0 := by
    have A : (∫ x,φ x*a' x)=(∫ x,φ x*a x) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change φ x*a' x=φ x*a x
      by_cases q : x∈U
      · rw [show a' x=a x from indicator_of_mem q a]
      · rw [image_eq_zero_of_notMem_tsupport (fun z=>q (p.2.2 z)),zero_mul,zero_mul]
    have B : (∫ x,φ x*b' x)=(∫ x,φ x*b x) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change φ x*b' x=φ x*b x
      by_cases q : x∈U
      · rw [show b' x=b x from indicator_of_mem q b]
      · rw [image_eq_zero_of_notMem_tsupport (fun z=>q (p.2.2 z)),zero_mul,zero_mul]
    have ai := p.integrable_mul (aI.locallyIntegrable.locallyIntegrableOn _)
    have bi := p.integrable_mul (bI.locallyIntegrable.locallyIntegrableOn _)
    have eq : (fun x=>φ x*h x)=(fun x=>φ x*a' x-φ x*b' x) := by
      funext x
      unfold h
      exact mul_sub _ _ _
    rw [eq,integral_sub ai bi,A,B,t φ p,sub_self]
  have zero := actualGraph_same_density_detected_by_local_tests Ω h hI tst
  filter_upwards [zero,ae_restrict_mem Ω.isOpen.measurableSet] with x q hx
  apply sub_eq_zero.mp
  have hm : x∈U := hx
  change U.indicator a x-U.indicator b x=0 at q
  rwa [indicator_of_mem hm,indicator_of_mem hm] at q

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_local_test_density_identification
