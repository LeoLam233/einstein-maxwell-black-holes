import TOD2_REALIZATION_KN_ACTUAL_PRODUCT_CARRIER_MANIFOLD_R6
import MODEL_FOUNDATION_R3

/-! The true product charts have a fixed linear readback into the
published spacetime coordinate model. This retains the order
(time, radius, first angular chart coordinate, second), not an
unspecified isomorphism of the two four-dimensional spaces. -/
namespace EMClassification.KNConverse
open Set
open scoped Manifold
noncomputable section
set_option autoImplicit false

def knProductToPublishedModelLinear : KNFourProductModel ≃ₗ[ℝ] SpaceTimeModel where
  toFun p := WithLp.toLp 2 ![p.1,p.2.1,p.2.2.1,p.2.2.2]
  invFun z := (z 0,z 1,z 2,z 3)
  left_inv p := by
    rfl
  right_inv z := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  map_add' p q := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  map_smul' c p := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl

def knProductToPublishedModel : KNFourProductModel ≃L[ℝ] SpaceTimeModel :=
  knProductToPublishedModelLinear.toContinuousLinearEquiv

theorem kn_actual_product_to_published_fixed_axis_values (p:KNFourProductModel) :
    knProductToPublishedModel p 0=p.1 ∧ knProductToPublishedModel p 1=p.2.1 ∧
    knProductToPublishedModel p 2=p.2.2.1 ∧ knProductToPublishedModel p 3=p.2.2.2 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_product_to_published_fixed_axis_values
