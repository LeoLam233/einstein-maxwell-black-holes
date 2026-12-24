import C30RSeatSpin.OriginalPhysicalUnitTwoSphereHasItsGenuineNonboundingModTwoTopGenerator
import C30RSeatSpin.OriginalPhysicalContractibleRoomPaysTheTrueRelativeThirdGeneratorFromItsOwnSubspace
import C30RSeatSpin.OriginalPhysicalChartBallRelativeToItsTruePunctureHasVanishingSecondHomology

/-! The genuine local orientation in the actual Euclidean model room:
the true local singular pair with one point removed has one nonzero
relative degree-three generator.  It is the filling of the original
angular sphere's true two-cycle in that very chart ball. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Metric Convexity Tod4 EMClassification.Tod3.SpinClifford
open scoped Topology
noncomputable section
set_option autoImplicit false

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private theorem localOrientationSumTwice {n : ℕ} (v : NativeChain X n) : v+v=0 := by
  ext p
  exact (show ∀c : ZMod 2,c+c=0 by decide) _

theorem a_genuine_homotopy_equivalence_transports_one_original_nonzero_second_cycle_and_its_exact_spanning_law
    (h : ContinuousMap.HomotopyEquiv X Y) (R : OriginalSecondCycleGenerator X) :
    Nonempty (OriginalSecondCycleGenerator Y) := by
  let C := nativeChainPush h.toFun 2 R.cycle
  have closed : nativeDel2 Y C=0 := by
    dsimp only [C]
    rw [nativeDel2_push,R.closed,map_zero]
  refine ⟨⟨C,closed,?_,?_⟩⟩
  · rintro ⟨v,hv⟩
    obtain ⟨H⟩:=h.left_inv
    obtain ⟨w,e⟩:=the_actual_original_singular_homotopy_is_read_on_every_genuine_positive_degree_cycle H 1 R.cycle
      ((original_standard_degree_boundary_two_is_the_same_native_boundary R.cycle).trans R.closed)
    rw [original_standard_degree_boundary_three_is_the_same_native_boundary,
      actual_native_singular_chain_push_preserves_the_identical_continuous_composition,LinearMap.comp_apply,
      (pinnedOriginalContractionProof% actual_original_native_id_acts_on_the_same_chain)] at e
    change nativeChainPush h.invFun 2 C=nativeDel3 X w+R.cycle at e
    refine R.nonzero ⟨w+nativeChainPush h.invFun 3 v,?_⟩
    rw [map_add,nativeDel3_push,hv,e,←add_assoc,localOrientationSumTwice,zero_add]
  · intro z hz
    let v := nativeChainPush h.invFun 2 z
    have dv : nativeDel2 X v=0 := by
      dsimp only [v]
      rw [nativeDel2_push,hz,map_zero]
    obtain ⟨a,w,hw⟩:=R.spans v dv
    obtain ⟨H⟩:=h.right_inv
    obtain ⟨t,e⟩:=the_actual_original_singular_homotopy_is_read_on_every_genuine_positive_degree_cycle H 1 z
      ((original_standard_degree_boundary_two_is_the_same_native_boundary z).trans hz)
    rw [original_standard_degree_boundary_three_is_the_same_native_boundary,
      actual_native_singular_chain_push_preserves_the_identical_continuous_composition,LinearMap.comp_apply,
      (pinnedOriginalContractionProof% actual_original_native_id_acts_on_the_same_chain)] at e
    change nativeChainPush h.toFun 2 v=nativeDel3 Y t+z at e
    rw [hw,map_add,map_smul,←nativeDel3_push] at e
    let D := nativeDel3 Y (nativeChainPush h.toFun 3 w)
    change a • C+D=nativeDel3 Y t+z at e
    refine ⟨a,t+nativeChainPush h.toFun 3 w,?_⟩
    rw [map_add]
    change z=a • C+(nativeDel3 Y t+D)
    calc
      z=nativeDel3 Y t+(nativeDel3 Y t+z) := by rw [←add_assoc,localOrientationSumTwice,zero_add]
      _=nativeDel3 Y t+(a • C+D) := by rw [←e]
      _=_ := by ac_rfl

theorem the_actual_three_dimensional_cartesian_room_has_its_one_true_nonbounding_mod_two_local_orientation_class_at_its_center
    (q : SpaceModel) (r : ℝ) (hr : 0<r) :
    Nonempty (OriginalRelativeThirdGenerator
      ({(⟨q,Metric.mem_ball_self hr⟩ : Metric.ball q r)}ᶜ : Set (Metric.ball q r))) := by
  let W := Metric.ball q r
  let x₀ : W := ⟨q,Metric.mem_ball_self hr⟩
  let B := ({x₀}ᶜ : Set W)
  let Q := Ioo (0:ℝ) r
  letI : ContractibleSpace Q :=
    (convex_Ioo (0:ℝ) r).contractibleSpace ⟨r/2,half_pos hr,half_lt_self hr⟩
  obtain ⟨H⟩:=ContractibleSpace.hequiv Q Unit
  let JR := ((ContinuousMap.HomotopyEquiv.refl Angle).prodCongr H).trans (Homeomorph.prodUnique Angle Unit).toHomotopyEquiv
  let E : ContinuousMap.HomotopyEquiv B Angle :=
    (((originalChartBallPunctureAsRealSubspace q r hr).trans (genuinePuncturedBallPolar q r)).toHomotopyEquiv).trans JR
  obtain ⟨p,hp⟩:=exists_norm_eq SpaceModel (show 0≤(1:ℝ) by norm_num)
  obtain ⟨a,ha⟩:=exists_norm_eq OriginalPhysicalCirclePlane (show 0≤(1:ℝ) by norm_num)
  let p₀ : Angle := ⟨p,by simpa only [Metric.mem_sphere,dist_zero_right] using hp⟩
  let a₀ : OriginalPhysicalUnitCircle := ⟨a,by simpa only [Metric.mem_sphere,dist_zero_right] using ha⟩
  obtain ⟨K⟩:=the_actual_original_unit_two_sphere_has_one_genuine_nonzero_mod_two_top_cycle_generating_all_its_second_classes p₀ a₀
  obtain ⟨L⟩:=a_genuine_homotopy_equivalence_transports_one_original_nonzero_second_cycle_and_its_exact_spanning_law E.symm K
  letI : ContractibleSpace W := (convex_ball q r).contractibleSpace ⟨q,Metric.mem_ball_self hr⟩
  obtain ⟨b,⟨J⟩⟩:=id_nullhomotopic W
  obtain ⟨G,_⟩:=the_actual_subspaces_top_second_cycle_pays_the_same_contractible_rooms_genuine_relative_third_generator B b J L
  exact ⟨G⟩

#print axioms a_genuine_homotopy_equivalence_transports_one_original_nonzero_second_cycle_and_its_exact_spanning_law
#print axioms the_actual_three_dimensional_cartesian_room_has_its_one_true_nonbounding_mod_two_local_orientation_class_at_its_center
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
