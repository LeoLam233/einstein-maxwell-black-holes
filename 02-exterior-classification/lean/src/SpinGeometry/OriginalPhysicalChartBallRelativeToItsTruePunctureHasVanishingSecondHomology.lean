import C30RSeatSpin.OriginalPhysicalLocalRelativeSecondHomologyVanishesInTheContractibleRoom
import C30RSeatSpin.PuncturedRoom

/-! The actual three-dimensional chart puncture appearing in local
duality has vanishing relative H₂ over the genuine mod-two singular
pair. The simply connected part is the previously checked true
punctured ball, with the original angle and radius, not a new model. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity Metric Tod4 CategoryTheory Limits
open scoped Topology
noncomputable section
set_option autoImplicit false

def originalChartBallPunctureAsRealSubspace (q : SpaceModel) (r : ℝ) (hr : 0<r) :
    (({(⟨q,Metric.mem_ball_self hr⟩ : Metric.ball q r)}ᶜ : Set (Metric.ball q r))) ≃ₜ puncturedRoom q r where
  toFun y := ⟨y.val.val,y.val.property,by
    intro h
    exact y.property (Subtype.ext h)⟩
  invFun z := ⟨⟨z.val,z.property.1⟩,by
    intro h
    exact z.property.2 (congrArg Subtype.val h)⟩
  left_inv y := Subtype.ext (Subtype.ext rfl)
  right_inv z := Subtype.ext rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem the_actual_original_cartesian_ball_relative_to_its_true_puncture_has_zero_mod_two_singular_second_homology
    (q : SpaceModel) (r : ℝ) (hr : 0<r) :
    IsZero (originalRelativeSingularH2
      ({(⟨q,Metric.mem_ball_self hr⟩ : Metric.ball q r)}ᶜ : Set (Metric.ball q r))) := by
  let X := Metric.ball q r
  let x₀ : X := ⟨q,Metric.mem_ball_self hr⟩
  let B := ({x₀}ᶜ : Set X)
  let e : B ≃ₜ puncturedRoom q r := originalChartBallPunctureAsRealSubspace q r hr
  letI : SimplyConnectedSpace (puncturedRoom q r) :=
    (actual_native_punctured_three_ball_is_locally_path_and_simply_connected q r hr).2
  letI : SimplyConnectedSpace B := e.toHomotopyEquiv.simplyConnectedSpace
  letI : ContractibleSpace X := (convex_ball q r).contractibleSpace ⟨q,Metric.mem_ball_self hr⟩
  obtain ⟨b,⟨H⟩⟩:=id_nullhomotopic X
  exact an_actual_contractible_room_with_its_own_simply_connected_relative_subspace_has_zero_standard_singular_second_homology B b H

#print axioms the_actual_original_cartesian_ball_relative_to_its_true_puncture_has_zero_mod_two_singular_second_homology
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
