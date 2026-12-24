import CHRONOLOGY_FIXED_CONE_GEOMETRY_R4
import CHRONOLOGY_PHYSICAL_CHART_BRIDGE_R4
import Mathlib.Topology.Algebra.Module.FiniteDimension

open Set Function Filter
open scoped Topology Manifold
namespace EMClassification
noncomputable section

/-- The box coordinate once the actual future vertical sign η is
chosen in the written Lorentz frame. -/
def fluxBoxFrame (η : ℝ) (hη : η^2 = 1) : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel := by
  let J : (ℝ × SpaceModel) ≃ₗ[ℝ] SpaceTimeModel :=
    { toFun := fun z => WithLp.toLp 2 (Fin.cons (η*z.1) (fun i => z.2 i))
      invFun := fun x => (η*x 0,WithLp.toLp 2 (fun i : Fin 3 => x i.succ))
      left_inv := by
        intro z
        refine Prod.ext ?_ ?_
        · change η*(η*z.1) = z.1
          rw [← mul_assoc,← pow_two,hη,one_mul]
        · ext i
          change z.2 i = z.2 i
          rfl
      right_inv := by
        intro z
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · change η*(η*z 0) = z 0
          rw [← mul_assoc,← pow_two,hη,one_mul]
        · change z j.succ = z j.succ
          rfl
      map_add' := by
        intro x y
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · change η*(x.1+y.1) = η*x.1+η*y.1
          exact mul_add _ _ _
        · change x.2 j + y.2 j = x.2 j + y.2 j
          rfl
      map_smul' := by
        intro r x
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · change η*(r*x.1) = r*(η*x.1)
          ring
        · change r*(x.2 j) = r*(x.2 j)
          rfl }
  exact J.toContinuousLinearEquiv

theorem fluxBoxFrame_vertical (η : ℝ) (hη : η^2=1) :
    fluxBoxFrame η hη (1,0) = chronologyFixedTimeVector η := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change η * (1:ℝ) = _
    simp [chronologyFixedTimeVector]
  · change (0:ℝ) = _
    simp [chronologyFixedTimeVector]

end
end EMClassification

#print axioms EMClassification.fluxBoxFrame_vertical
