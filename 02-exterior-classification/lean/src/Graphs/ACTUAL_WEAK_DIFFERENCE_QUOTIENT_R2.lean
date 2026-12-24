import TOD4_GRAPH_CHORD_LINEARIZATION_R2
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import DOC_ACTUAL_END_METRIC_READ_R3

/-! Exact actual local weak difference quotient on a Euclidean
graph box. The shifted test keeps its gradient and sign by actual
Lebesgue translation; it is not an independently prescribed weak
equation. Compact support in the common subbox supplies the two
weak test evaluations. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology BigOperators
noncomputable section

def stationaryGraphWeakIntegrand (F : SpaceModel → Ix3→ℝ) (S ψ : SpaceModel→ℝ)
    (x : SpaceModel) : ℝ :=
  (∑ i : Ix3, F x i*fderiv ℝ ψ x (endUnitAxis i))+S x*ψ x

def stationaryGraphTranslatedTest (b : SpaceModel) (ψ : SpaceModel→ℝ) : SpaceModel→ℝ :=
  fun y => ψ (-b+y)

theorem stationaryGraphTranslatedTest_actual_derivative
    (b x v : SpaceModel) (ψ : SpaceModel→ℝ) (hψ : DifferentiableAt ℝ ψ x) :
    fderiv ℝ (stationaryGraphTranslatedTest b ψ) (b+x) v = fderiv ℝ ψ x v := by
  let I : SpaceModel→L[ℝ] SpaceModel := ContinuousLinearMap.id ℝ SpaceModel
  have h₁ : HasFDerivAt (fun y : SpaceModel => -b+y) I (b+x) :=
    I.hasFDerivAt.const_add (-b)
  have he : -b+(b+x)=x := neg_add_cancel_left b x
  have h₂ : HasFDerivAt ψ (fderiv ℝ ψ x) (-b+(b+x)) := by rw [he]; exact hψ.hasFDerivAt
  have h := congrArg (fun A : SpaceModel→L[ℝ] ℝ => A v) (h₂.comp (b+x) h₁).fderiv
  exact h

theorem stationaryGraphWeak_test_translation
    (F : SpaceModel→Ix3→ℝ) (S ψ : SpaceModel→ℝ) (b : SpaceModel)
    (hψ : ∀ x,DifferentiableAt ℝ ψ x) :
    (∫ x, stationaryGraphWeakIntegrand (fun y => F (b+y)) (fun y => S (b+y)) ψ x) =
      ∫ x,stationaryGraphWeakIntegrand F S (stationaryGraphTranslatedTest b ψ) x := by
  let G := stationaryGraphWeakIntegrand F S (stationaryGraphTranslatedTest b ψ)
  calc
    _ = ∫ x,G (b+x) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      unfold G stationaryGraphWeakIntegrand
      simp only [stationaryGraphTranslatedTest_actual_derivative b x _ ψ (hψ x),
        stationaryGraphTranslatedTest,neg_add_cancel_left]
    _ = _ := by rw [integral_add_left_eq_self (μ:=volume) G b]

theorem actualStationaryGraphWeak_difference_quotient
    (F : SpaceModel→Ix3→ℝ) (S ψ : SpaceModel→ℝ) (b : SpaceModel) (h : ℝ)
    (hψ : ∀ x,DifferentiableAt ℝ ψ x)
    (hWeak : (∫ x,stationaryGraphWeakIntegrand F S ψ x)=0)
    (hWeakTr : (∫ x,stationaryGraphWeakIntegrand F S (stationaryGraphTranslatedTest b ψ) x)=0)
    (hI : Integrable (stationaryGraphWeakIntegrand F S ψ))
    (hIt : Integrable (stationaryGraphWeakIntegrand (fun y => F (b+y)) (fun y => S (b+y)) ψ)) :
    (∫ x,stationaryGraphWeakIntegrand
      (fun y i => (F (b+y) i-F y i)/h) (fun y => (S (b+y)-S y)/h) ψ x)=0 := by
  let J := stationaryGraphWeakIntegrand F S ψ
  let U := stationaryGraphWeakIntegrand (fun y => F (b+y)) (fun y => S (b+y)) ψ
  have hU : (∫ x,U x)=0 := (stationaryGraphWeak_test_translation F S ψ b hψ).trans hWeakTr
  have hEq (x : SpaceModel) :
      stationaryGraphWeakIntegrand (fun y i => (F (b+y) i-F y i)/h)
        (fun y => (S (b+y)-S y)/h) ψ x = h⁻¹*(U x-J x) := by
    let q := fun i : Ix3 => fderiv ℝ ψ x (endUnitAxis i)
    have hS : (∑ i : Ix3,((F (b+x) i-F x i)/h)*q i) =
        h⁻¹*((∑ i : Ix3,F (b+x) i*q i)-(∑ i : Ix3,F x i*q i)) := by
      rw [← Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [div_eq_mul_inv]
      ring
    change (∑ i : Ix3,((F (b+x) i-F x i)/h)*q i)+((S (b+x)-S x)/h)*ψ x =
      h⁻¹*(((∑ i : Ix3,F (b+x) i*q i)+S (b+x)*ψ x)-
        ((∑ i : Ix3,F x i*q i)+S x*ψ x))
    rw [hS,div_eq_mul_inv]
    ring
  rw [integral_congr_ae (Eventually.of_forall hEq),integral_const_mul,
    integral_sub hIt hI,hU,hWeak,sub_self,mul_zero]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.stationaryGraphTranslatedTest_actual_derivative
#print axioms EMClassification.Tod4.stationaryGraphWeak_test_translation
#print axioms EMClassification.Tod4.actualStationaryGraphWeak_difference_quotient