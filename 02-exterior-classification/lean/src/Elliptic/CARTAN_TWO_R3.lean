import MODEL_FOUNDATION_R3
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! C30R L2960: Cartan on the unmodified Maxwell field, in the actual
Einstein–Maxwell coordinate conventions. No division by g(T,T). -/
namespace EMClassification.Tod4
open Set Filter
open scoped BigOperators Manifold Topology
noncomputable section

abbrev CoordOne := SpaceTimeModel → Ix4 → ℝ
abbrev CoordVector := SpaceTimeModel → Ix4 → ℝ

def contractTwo (X : CoordVector) (B : Cov2) : CoordOne :=
  fun x j => ∑ a : Ix4, X x a * B x a j

def dOne (A : CoordOne) (x : SpaceTimeModel) (i j : Ix4) : ℝ :=
  chartPartial (fun y => A y j) x i - chartPartial (fun y => A y i) x j

/-- The two lower indices of the Lie derivative, with the same
    convention for the array as in `exteriorDerivative`. -/
def lieTwo (X : CoordVector) (B : Cov2) (x : SpaceTimeModel) (i j : Ix4) : ℝ :=
  ∑ a : Ix4, (X x a * chartPartial (fun y => B y i j) x a +
    chartPartial (fun y => X y a) x i * B x a j +
    chartPartial (fun y => X y a) x j * B x i a)

theorem chartPartial_contractTwo (X : CoordVector) (B : Cov2)
    (x : SpaceTimeModel) (i j : Ix4)
    (hX : ∀ a, DifferentiableAt ℝ (fun y => X y a) x)
    (hB : ∀ a b, DifferentiableAt ℝ (fun y => B y a b) x) :
    chartPartial (fun y => contractTwo X B y j) x i =
      ∑ a : Ix4, (chartPartial (fun y => X y a) x i * B x a j +
        X x a * chartPartial (fun y => B y a j) x i) := by
  classical
  let A : Ix4 → SpaceTimeModel → ℝ := fun a y => X y a * B y a j
  have hA : ∀ a ∈ (Finset.univ : Finset Ix4), DifferentiableAt ℝ (A a) x :=
    fun a _ => (hX a).mul (hB a j)
  unfold chartPartial
  change fderiv ℝ (fun y => ∑ a : Ix4, A a y) x (eAxis i) = _
  calc
    _ = ∑ a : Ix4, fderiv ℝ (A a) x (eAxis i) := by
      simpa only [sum_apply] using
        congrArg (fun L : SpaceTimeModel →L[ℝ] ℝ => L (eAxis i)) (fderiv_fun_sum hA)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      change fderiv ℝ (fun y => X y a * B y a j) x (eAxis i) = _
      have hm := fderiv_fun_mul (hX a) (hB a j)
      have hmi := congrArg (fun L : SpaceTimeModel →L[ℝ] ℝ => L (eAxis i)) hm
      simp only [add_apply, smul_apply, smul_eq_mul] at hmi
      calc
        _ = _ := hmi
        _ = _ := by ring

/-- Full Cartan formula, not just its stationary closed special case. -/
theorem cartanTwo (X : CoordVector) (B : Cov2)
    (x : SpaceTimeModel) (i j : Ix4)
    (hX : ∀ a, DifferentiableAt ℝ (fun y => X y a) x)
    (hB : ∀ a b, DifferentiableAt ℝ (fun y => B y a b) x)
    (hAlt : ∀ y a b, B y a b = -B y b a) :
    dOne (contractTwo X B) x i j =
      lieTwo X B x i j - ∑ a : Ix4, X x a * exteriorDerivative B x a i j := by
  classical
  unfold dOne lieTwo
  rw [chartPartial_contractTwo X B x i j hX hB,
    chartPartial_contractTwo X B x j i hX hB,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hj : (fun y => B y j a) = (fun y => -B y a j) := funext fun y => hAlt y j a
  unfold exteriorDerivative
  rw [hj, hAlt x i a]
  simp only [chartPartial, fderiv_fun_neg, neg_apply]
  ring

theorem coordTensor_skew {M : Type*} [TopologicalSpace M]
    [ChartedSpace SpaceTimeModel M] (F : MetricField M)
    (hF : IsAlternating F) (p : M) (x : SpaceTimeModel) (i j : Ix4) :
    coordTensor F p x i j = -coordTensor F p x j i := by
  let e := extChartAt STModel p
  let J := mfderiv STModel STModel e.symm x
  let u := J (eAxis i)
  let v := J (eAxis j)
  change F (e.symm x) u v = -F (e.symm x) v u
  have hh := hF (e.symm x) (u + v)
  simp only [map_add, add_apply] at hh
  rw [hF _ u, hF _ v] at hh
  linarith

theorem actualMaxwell_electricContractionClosed {M : Type*} [TopologicalSpace M]
    [ChartedSpace SpaceTimeModel M] (g F : MetricField M)
    (heq : PhysicalEquations g F) (hF : IsAlternating F)
    (hsmooth : SmoothTwoTensor F) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target)
    (X : CoordVector) (hX : ∀ a, DifferentiableAt ℝ (fun y => X y a) x)
    (hLie : ∀ i j, lieTwo X (coordTensor F p) x i j = 0)
    (i j : Ix4) :
    dOne (contractTwo X (coordTensor F p)) x i j = 0 := by
  have hB : ∀ a b, DifferentiableAt ℝ (fun y => coordTensor F p y a b) x := by
    intro a b
    exact ((hsmooth p (eAxis a) (eAxis b) x hx).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hx)).differentiableAt (by simp)
  rw [cartanTwo X (coordTensor F p) x i j hX hB (coordTensor_skew F hF p),
      hLie i j]
  simp [(heq p x hx).2.1]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.chartPartial_contractTwo
#print axioms EMClassification.Tod4.cartanTwo
#print axioms EMClassification.Tod4.coordTensor_skew
#print axioms EMClassification.Tod4.actualMaxwell_electricContractionClosed
