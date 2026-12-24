import TOD4_S1_ACTUAL_WEAK_HEIGHT_CONTACT_PARTIAL_AE_R3
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.Prod

/-! Fubini on the actual Cartesian product transports the exact
one-variable contact derivative equality to the physical chart.
The slopes are genuine derivatives of the same two restrictions. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section

theorem actualS1_Fubini_same_cartesian_partial_at_weak_endpoint_contact
    {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : Measure Z) (f g : Z×ℝ→ℝ) (F : Continuous f) (G : Continuous g)
    (Lf Lg : NNReal) (lF : ∀ z,LipschitzWith Lf (fun t=>f (z,t)))
    (lG : ∀ z,LipschitzWith Lg (fun t=>g (z,t))) :
    ∀ᵐ p ∂(μ.prod (volume : Measure ℝ)),f p=g p→
      deriv (fun t=>f (p.1,t)) p.2=deriv (fun t=>g (p.1,t)) p.2 := by
  let Df := fun p : Z×ℝ=>deriv (fun t=>f (p.1,t)) p.2
  let Dg := fun p : Z×ℝ=>deriv (fun t=>g (p.1,t)) p.2
  have fB : Measurable Df := measurable_deriv_with_param
    (f:=fun z t=>f (z,t)) F
  have gB : Measurable Dg := measurable_deriv_with_param
    (f:=fun z t=>g (z,t)) G
  have C : MeasurableSet {p : Z×ℝ | f p=g p} := by
    have E : {p : Z×ℝ | f p=g p}={p | f p≤g p}∩{p | g p≤f p}:= by
      ext p
      exact le_antisymm_iff
    rw [E]
    exact (measurableSet_le F.measurable G.measurable).inter (measurableSet_le G.measurable F.measurable)
  have D : MeasurableSet {p : Z×ℝ | Df p=Dg p} := by
    have E : {p : Z×ℝ | Df p=Dg p}={p | Df p≤Dg p}∩{p | Dg p≤Df p} := by
      ext p
      exact le_antisymm_iff
    rw [E]
    exact (measurableSet_le fB gB).inter (measurableSet_le gB fB)
  have M : MeasurableSet {p : Z×ℝ | f p=g p→Df p=Dg p} := by
    convert C.compl.union D using 1
    ext p
    exact imp_iff_not_or
  apply (Measure.ae_prod_iff_ae_ae M).mpr
  exact Eventually.of_forall (fun z=>actualS1_real_line_same_weak_partial_on_endpoint_contact
    (fun t=>f (z,t)) (fun t=>g (z,t)) (lF z) (lG z))

theorem actualS1_physical_axis_restriction_reads_the_same_frechet_partial
    {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (K : (Z×ℝ)→L[ℝ] X) (f : X→ℝ) (p : Z×ℝ)
    (F : DifferentiableAt ℝ f (K p)) :
    deriv (fun t=>f (K (p.1,t))) p.2 =
      fderiv ℝ f (K p) (K (0,1)) := by
  have D : HasDerivAt (fun t : ℝ=>(p.1,t)) (0,1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have U : HasDerivAt (fun t : ℝ=>K (p.1,t)) (K (0,1)) p.2 :=
    K.hasFDerivAt.comp_hasDerivAt p.2 D
  exact (F.hasFDerivAt.comp_hasDerivAt p.2 U).deriv

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualS1_Fubini_same_cartesian_partial_at_weak_endpoint_contact
#print axioms EMClassification.Tod4.actualS1_physical_axis_restriction_reads_the_same_frechet_partial
