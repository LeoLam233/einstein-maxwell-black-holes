import EINSTEIN_MAXWELL
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

def chartVolumeDensity (g : Cov2) (x : SpaceTimeModel) : ℝ :=
  Real.sqrt |(g x).det|

def chartVectorDivergence (g : Cov2) (X : SpaceTimeModel → SpaceTimeModel) (x : SpaceTimeModel) : ℝ :=
  ∑ i, (chartPartial (fun y => X y i) x i + ∑ j, christoffel g x i i j * X x j)

def chartWeightedDivergence (ρ : SpaceTimeModel → ℝ) (X : SpaceTimeModel → SpaceTimeModel)
    (x : SpaceTimeModel) : ℝ :=
  ∑ i, chartPartial (fun y => ρ y * X y i) x i

theorem chartWeightedDivergence_read (g : Cov2) (ρ : SpaceTimeModel → ℝ)
    (X : SpaceTimeModel → SpaceTimeModel) (x : SpaceTimeModel)
    (hρ : DifferentiableAt ℝ ρ x)
    (hX : ∀ i, DifferentiableAt ℝ (fun y => X y i) x)
    (hlog : ∀ j, chartPartial ρ x j = ρ x * ∑ i, christoffel g x i i j) :
    chartWeightedDivergence ρ X x = ρ x * chartVectorDivergence g X x := by
  have hp (i : Ix4) : chartPartial (fun y => ρ y * X y i) x i =
      ρ x * chartPartial (fun y => X y i) x i + X x i * chartPartial ρ x i := by
    unfold chartPartial
    change fderiv ℝ (ρ * fun y => X y i) x (eAxis i) = _
    rw [(hρ.hasFDerivAt.mul (hX i).hasFDerivAt).fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul]
  unfold chartWeightedDivergence chartVectorDivergence
  simp_rw [hp,hlog,Finset.sum_add_distrib, Finset.mul_sum]
  rw [mul_add,Finset.mul_sum,Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem volumeSqrtAbs_deriv {F : ℝ → ℝ} {s d τ : ℝ} (hF : HasDerivAt F d s)
    (hneg : F s < 0) (hlog : d = F s * τ) :
    HasDerivAt (fun t => Real.sqrt |F t|) (Real.sqrt |F s| * τ / 2) s := by
  have hn : HasDerivAt (fun t => -F t) (-d) s := hF.neg
  have hh := hn.sqrt (neg_ne_zero.mpr hneg.ne)
  have he : -d / (2 * Real.sqrt (-F s)) = Real.sqrt |F s| * τ / 2 := by
    rw [hlog,abs_of_neg hneg]
    have hR : Real.sqrt (-F s) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hneg)).ne'
    field_simp
    rw [Real.sq_sqrt (neg_nonneg.mpr hneg.le)]
    ring
  rw [← he]
  apply hh.congr_of_eventuallyEq
  exact (hF.continuousAt.eventually (Iio_mem_nhds hneg)).mono (fun _ h =>
    congrArg Real.sqrt (abs_of_neg h))

end
end EMClassification

#print axioms EMClassification.chartWeightedDivergence_read
#print axioms EMClassification.volumeSqrtAbs_deriv
