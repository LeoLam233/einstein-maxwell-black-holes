import TOD4_GRAPH_ACTUAL_CLOSED_FILLING_DOUBLE_R3
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification.Tod4
noncomputable section
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

instance (d : X→ℝ) : MeasurableSpace (ActualFillingDouble d) :=
  inferInstanceAs (MeasurableSpace {x : ℝ×X //
    x∈range (fun y : Bool×X=>actualFillingDoubleCopies d y.1 y.2)})

instance (d : X→ℝ) [SecondCountableTopology X] : BorelSpace (ActualFillingDouble d) :=
  inferInstanceAs (BorelSpace {x : ℝ×X //
    x∈range (fun y : Bool×X=>actualFillingDoubleCopies d y.1 y.2)})

def actualFillingDoubleSameCopyVolume (d : X→ℝ)
    (μ : Measure X) : Measure (ActualFillingDouble d) :=
  Measure.map (actualFillingDoubleIncl d true) μ +
  Measure.map (actualFillingDoubleIncl d false) μ

def actualFillingDoubleReflectionHomeomorph (d : X→ℝ) :
    ActualFillingDouble d ≃ₜ ActualFillingDouble d where
  toEquiv :=
    { toFun := actualFillingDoubleReflect d
      invFun := actualFillingDoubleReflect d
      left_inv := (actualFillingDouble_reflection_is_continuous_involution d).2
      right_inv := (actualFillingDouble_reflection_is_continuous_involution d).2 }
  continuous_toFun := (actualFillingDouble_reflection_is_continuous_involution d).1
  continuous_invFun := (actualFillingDouble_reflection_is_continuous_involution d).1

/-- The reference volume on the exact filling double is the sum of
pushforwards of the *same* original copy measure. The sign reflection
is therefore measure preserving, including on every local test. -/
theorem actualFilling_reflection_preserves_true_double_copy_volume
    [SecondCountableTopology X] (d : X→ℝ) (D : Continuous d) (μ : Measure X) :
    MeasurePreserving (actualFillingDoubleReflect d)
      (actualFillingDoubleSameCopyVolume d μ) (actualFillingDoubleSameCopyVolume d μ) ∧
    MeasurableEmbedding (actualFillingDoubleReflect d) := by
  let r := actualFillingDoubleReflectionHomeomorph d
  have rm : Measurable (actualFillingDoubleReflect d) := r.continuous.measurable
  have e₁ := (actualFillingDouble_incl_continuous d D true).measurable
  have e₀ := (actualFillingDouble_incl_continuous d D false).measurable
  refine ⟨⟨rm,?_⟩,r.measurableEmbedding⟩
  unfold actualFillingDoubleSameCopyVolume
  rw [Measure.map_add _ _ rm,Measure.map_map rm e₁,Measure.map_map rm e₀]
  have t₁ : actualFillingDoubleReflect d∘actualFillingDoubleIncl d true=actualFillingDoubleIncl d false :=
    funext fun x=>actualFillingDouble_reflection_reads_same_incl d true x
  have t₀ : actualFillingDoubleReflect d∘actualFillingDoubleIncl d false=actualFillingDoubleIncl d true :=
    funext fun x=>actualFillingDouble_reflection_reads_same_incl d false x
  rw [t₀,t₁,add_comm]

/-- The two single-copy integrals do not add a fake surface measure:
a null seam for the original physical copy is null on the double. -/
theorem actualFilling_reflected_same_copy_volume_has_no_extra_join_measure
    [SecondCountableTopology X] (d : X→ℝ) (D : Continuous d) (μ : Measure X) (H : μ {x|d x=0}=0) :
    (actualFillingDoubleSameCopyVolume d μ) {z|z.val.1=0}=0 := by
  let S : Set (ActualFillingDouble d) := {z|z.val.1=0}
  have M : MeasurableSet S := by
    have C : Continuous (fun z : ActualFillingDouble d=>z.val.1) := continuous_fst.comp continuous_subtype_val
    have H : IsClosed S := isClosed_eq C continuous_const
    exact H.measurableSet
  have Q (s : Bool) : (actualFillingDoubleIncl d s) ⁻¹' S={x|d x=0} := by
    ext x
    cases s <;> simp [actualFillingDoubleIncl,actualFillingDoubleCopies,S]
  unfold actualFillingDoubleSameCopyVolume
  change (Measure.map (actualFillingDoubleIncl d true) μ+
    Measure.map (actualFillingDoubleIncl d false) μ) S=0
  rw [Measure.add_apply,Measure.map_apply (actualFillingDouble_incl_continuous d D true).measurable M,
    Measure.map_apply (actualFillingDouble_incl_continuous d D false).measurable M,
    Q true,Q false,H,add_zero]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualFilling_reflection_preserves_true_double_copy_volume
#print axioms EMClassification.Tod4.actualFilling_reflected_same_copy_volume_has_no_extra_join_measure
