import C30RSeatSpin.OriginalPhysicalPuncturedStereographicPlaneKeepsTheSameRealCircleFirstGenerator
import C30RSeatSpin.OriginalPhysicalTwoContractibleChartsAndOneTrueIntersectionFirstClassGenerateTheSecondClasses
import C30RSeatSpin.PuncturedRoom

/-! The actual mod-two top class of the Euclidean unit sphere, including
a genuine chain representative, its nonbounding statement, and its
spanning law.  The actual overlap is the actual punctured image of the
same stereographic chart; the same sphere appears in the old physical
three-dimensional room polar map. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity Metric Tod4
open scoped Topology 
noncomputable section
set_option autoImplicit false

private def originalTwoSphereOverlapIsTheRealPuncturedChart (p : Angle)
    [Fact (Module.finrank ℝ SpaceModel=2+1)] :
    ∃ m : OriginalPhysicalCirclePlane,
      Nonempty (((stereographic' 2 p).source∩(stereographic' 2 (-p)).source : Set Angle) ≃ₜ
        OriginalPhysicalPuncturedPlane m) := by
  let U : Set Angle := (stereographic' 2 p).source
  let V : Set Angle := (stereographic' 2 (-p)).source
  have Uname : U=({p}ᶜ : Set Angle) := stereographic'_source p
  have Vname : V=({-p}ᶜ : Set Angle) := stereographic'_source (-p)
  let f : U ≃ₜ OriginalPhysicalCirclePlane :=
    EMClassification.Tod3.SpinObstruction.actualSpinTheTrueStereographicWindowHomeomorphism 2 p
  have pNe : p≠-p := ne_neg_of_mem_unit_sphere ℝ p
  let w : U := ⟨-p,by rw [Uname]; exact pNe.symm⟩
  let m := f w
  let J (x : OriginalPhysicalCirclePlane) : Angle := (f.symm x).val
  have Jm : J m=-p := congrArg Subtype.val (f.symm_apply_apply w)
  have Jone : Injective J := Subtype.val_injective.comp f.symm.injective
  let v₁ (x : (U∩V : Set Angle)) : U := ⟨x.val,x.property.1⟩
  have v₁c : Continuous v₁ := continuous_subtype_val.subtype_mk _
  have v₁v (x : (U∩V : Set Angle)) : f (v₁ x)≠m := by
    intro he
    have e : v₁ x=w := f.injective he
    have vv (y : Angle) (v : y∈V) : y≠-p := by
      rw [Vname] at v
      exact v
    exact vv x.val x.property.2 (congrArg (fun y : U=>y.val) e)
  have wv (x : OriginalPhysicalPuncturedPlane m) : J x.val∈V := by
    rw [Vname]
    intro j
    exact x.property (Jone (j.trans Jm.symm))
  refine ⟨m,⟨{
    toFun := fun x=>⟨f (v₁ x),v₁v x⟩
    invFun := fun x=>⟨J x.val,(f.symm x.val).property,wv x⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := (f.continuous.comp v₁c).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp (f.symm.continuous.comp continuous_subtype_val)).subtype_mk _
  }⟩⟩
  · intro x
    apply Subtype.ext
    change (f.symm (f (v₁ x))).val=x.val
    exact congrArg (fun y : U=>y.val) (f.symm_apply_apply (v₁ x))
  · intro x
    apply Subtype.ext
    change f (f.symm x.val)=x.val
    exact f.apply_symm_apply x.val

theorem the_actual_original_unit_two_sphere_has_one_genuine_nonzero_mod_two_top_cycle_generating_all_its_second_classes
    (p : Angle) (q : OriginalPhysicalUnitCircle) :
    Nonempty (OriginalSecondCycleGenerator Angle) := by
  letI : Fact (Module.finrank ℝ SpaceModel=2+1) := ⟨by simp [SpaceModel]⟩
  let U : Set Angle := (stereographic' 2 p).source
  let V : Set Angle := (stereographic' 2 (-p)).source
  let E := OriginalPhysicalCirclePlane
  have Uname : U=({p}ᶜ : Set Angle) := stereographic'_source p
  have Vname : V=({-p}ᶜ : Set Angle) := stereographic'_source (-p)
  have pNe : p≠-p := ne_neg_of_mem_unit_sphere ℝ p
  have Uo : IsOpen U := (stereographic' 2 p).open_source
  have Vo : IsOpen V := (stereographic' 2 (-p)).open_source
  have cover : U∪V=univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : x=p
    · right
      rw [Vname,h]
      exact pNe
    · left
      rw [Uname]
      exact h
  let f : U ≃ₜ E :=
    EMClassification.Tod3.SpinObstruction.actualSpinTheTrueStereographicWindowHomeomorphism 2 p
  let g : V ≃ₜ E :=
    EMClassification.Tod3.SpinObstruction.actualSpinTheTrueStereographicWindowHomeomorphism 2 (-p)
  letI : ContractibleSpace (univ : Set E) :=
    (convex_univ : Convex ℝ (univ : Set E)).contractibleSpace ⟨0,mem_univ _⟩
  letI : ContractibleSpace E := (Homeomorph.Set.univ E).symm.contractibleSpace
  letI : ContractibleSpace U := f.contractibleSpace
  letI : ContractibleSpace V := g.contractibleSpace
  obtain ⟨u,⟨hu⟩⟩:=id_nullhomotopic U
  obtain ⟨v,⟨hv⟩⟩:=id_nullhomotopic V
  obtain ⟨m,⟨e⟩⟩:=originalTwoSphereOverlapIsTheRealPuncturedChart p
  obtain ⟨R⟩:=the_original_punctured_euclidean_plane_has_the_same_single_genuine_mod_two_first_generator_as_its_unit_circle m q
  obtain ⟨T⟩:=a_genuine_homotopy_equivalence_transports_one_original_nonzero_first_cycle_and_its_exact_spanning_law
    e.symm.toHomotopyEquiv R
  exact one_true_intersection_first_cycle_generator_of_two_actual_contractible_rooms_gives_one_genuine_second_cycle_generator
    U V Uo Vo cover u hu v hv T

#print axioms the_actual_original_unit_two_sphere_has_one_genuine_nonzero_mod_two_top_cycle_generating_all_its_second_classes
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
