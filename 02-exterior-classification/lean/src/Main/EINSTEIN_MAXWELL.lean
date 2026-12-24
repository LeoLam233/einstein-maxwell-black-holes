import PHYSICAL_GEOMETRY
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.GroupTheory.Perm.Sign

/-! Coordinate Einstein–Maxwell equations with zero cosmological constant.
    All entries below are the actual derivatives of the chart fields. -/
namespace EMClassification
open scoped BigOperators
noncomputable section

abbrev Ix4 := Fin 4
abbrev Cov2 := SpaceTimeModel → Matrix Ix4 Ix4 ℝ

def eAxis (i : Ix4) : SpaceTimeModel := WithLp.toLp 2 (fun j => if j=i then 1 else 0)
def chartPartial (u : SpaceTimeModel → ℝ) (x : SpaceTimeModel) (i : Ix4) : ℝ :=
  fderiv ℝ u x (eAxis i)

def christoffel (g : Cov2) (x : SpaceTimeModel) (a i j : Ix4) : ℝ :=
  (∑ b, ((g x)⁻¹) a b *
    (chartPartial (fun y => g y b j) x i + chartPartial (fun y => g y b i) x j -
      chartPartial (fun y => g y i j) x b))/2

def ricci (g : Cov2) (x : SpaceTimeModel) (i j : Ix4) : ℝ :=
  ∑ k, (chartPartial (fun y => christoffel g y k i j) x k -
        chartPartial (fun y => christoffel g y k i k) x j +
        ∑ l, (christoffel g x k k l * christoffel g x l i j -
              christoffel g x k j l * christoffel g x l i k))

def exteriorDerivative (F : Cov2) (x : SpaceTimeModel) (i j k : Ix4) : ℝ :=
  chartPartial (fun y => F y j k) x i + chartPartial (fun y => F y k i) x j +
    chartPartial (fun y => F y i j) x k

def raiseTwo (g F : Cov2) (x : SpaceTimeModel) : Matrix Ix4 Ix4 ℝ :=
  fun i j => ∑ a, ∑ b, ((g x)⁻¹) i a * ((g x)⁻¹) j b * F x a b

/-- The oriented alternating symbol, defined by the sign of the four-slot permutation. -/
def leviCivita (i j k l : Ix4) : ℝ :=
  ∑ p : Equiv.Perm Ix4, if p 0 = i ∧ p 1 = j ∧ p 2 = k ∧ p 3 = l
    then ((Equiv.Perm.sign p : ℤ) : ℝ) else 0

/-- Coordinate star in a positively oriented chart; reversal changes only the sign. -/
def hodgeTwo (g F : Cov2) (x : SpaceTimeModel) : Matrix Ix4 Ix4 ℝ :=
  fun i j => (Real.sqrt (-(g x).det)/2) *
    (∑ a, ∑ b, leviCivita i j a b * raiseTwo g F x a b)

def emStress (g F : Cov2) (x : SpaceTimeModel) (i j : Ix4) : ℝ :=
  (∑ a, ∑ b, F x i a * ((g x)⁻¹) a b * F x j b) -
    (g x i j / 4) * (∑ a, ∑ b, F x a b * raiseTwo g F x a b)

def EinsteinMaxwellAt (g F : Cov2) (x : SpaceTimeModel) : Prop :=
  (∀ i j, ricci g x i j = 2 * emStress g F x i j) ∧
  (∀ i j k, exteriorDerivative F x i j k = 0) ∧
  (∀ i j k, exteriorDerivative (hodgeTwo g F) x i j k = 0)

end
end EMClassification

#print axioms EMClassification.ricci
#print axioms EMClassification.hodgeTwo
#print axioms EMClassification.EinsteinMaxwellAt
