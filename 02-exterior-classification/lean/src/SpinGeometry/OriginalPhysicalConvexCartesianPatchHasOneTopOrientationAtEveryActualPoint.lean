import C30RSeatSpin.OriginalPhysicalBoundedConvexChartSupportsHaveTheirOwnActualHigherRelativeVanishing
import C30RSeatSpin.OriginalPhysicalFiniteCompactSupportsGlueOneGenuineGlobalOrientationClass

/-! A nonempty convex compact Cartesian chart patch possesses one
genuine relative top class whose restriction at *every* point of the
same patch is nonzero. Radial projection from an arbitrary point of
the patch is literally the same as the radial map after forgetting all
other excluded points. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Metric Convexity Tod4 EMClassification.Tod3.SpinClifford
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private theorem a_genuine_homotopy_equivalence_keeps_the_original_actual_nonbounding_two_cycle_nonbounding
    (E : ContinuousMap.HomotopyEquiv X Y) (S : OriginalSecondCycleGenerator X) :
    ¬∃ w : NativeChain Y 3,nativeDel3 Y w=nativeChainPush E.toFun 2 S.cycle := by
  rintro ⟨w,hw⟩
  obtain ⟨H⟩:=E.left_inv
  obtain ⟨v,e⟩:=the_actual_original_singular_homotopy_is_read_on_every_genuine_positive_degree_cycle H 1 S.cycle
    ((original_standard_degree_boundary_two_is_the_same_native_boundary S.cycle).trans S.closed)
  rw [original_standard_degree_boundary_three_is_the_same_native_boundary,
    actual_native_singular_chain_push_preserves_the_identical_continuous_composition,LinearMap.comp_apply,
    (pinnedOriginalContractionProof% actual_original_native_id_acts_on_the_same_chain)] at e
  let D := nativeDel3 X v
  have dd : D+D=0 := by ext p; exact (show ∀c : ZMod 2,c+c=0 by decide) _
  refine S.nonzero ⟨v+nativeChainPush E.invFun 3 w,?_⟩
  rw [map_add,nativeDel3_push,hw,e]
  change D+(D+S.cycle)=S.cycle
  rw [←add_assoc,dd,zero_add]

theorem one_actual_bounded_convex_cartesian_support_has_a_genuine_relative_top_orientation_nonbounding_at_every_point_of_that_same_support
    (A : Set SpaceModel) (cvx : Convex ℝ A) (a : SpaceModel) (ha : a∈A)
    (R : ℝ) (rp : 0<R) (contained : ∀ p∈A,A⊆Metric.ball p R) :
    ∃ Z : NativeChain SpaceModel 3,OriginalPhysicalTopOrientationOn A Z := by
  let U := (Aᶜ : Set SpaceModel)
  let u : C(U,SpaceModel) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨E, _⟩:=the_complement_of_a_true_bounded_convex_spatial_support_deforms_onto_its_own_round_angular_link A cvx a ha R rp (contained a ha)
  obtain ⟨x,hx⟩:=exists_norm_eq SpaceModel (show 0≤(1:ℝ) by norm_num)
  obtain ⟨y,hy⟩:=exists_norm_eq OriginalPhysicalCirclePlane (show 0≤(1:ℝ) by norm_num)
  let x₀ : Angle := ⟨x,by simpa only [Metric.mem_sphere,dist_zero_right] using hx⟩
  let y₀ : OriginalPhysicalUnitCircle := ⟨y,by simpa only [Metric.mem_sphere,dist_zero_right] using hy⟩
  obtain ⟨K⟩:=the_actual_original_unit_two_sphere_has_one_genuine_nonzero_mod_two_top_cycle_generating_all_its_second_classes x₀ y₀
  obtain ⟨S⟩:=a_genuine_homotopy_equivalence_transports_one_original_nonzero_second_cycle_and_its_exact_spanning_law E.symm K
  let X := SpaceModel
  letI : ContractibleSpace (univ : Set X) := (convex_univ : Convex ℝ (univ : Set X)).contractibleSpace ⟨0,mem_univ _⟩
  letI : ContractibleSpace X := (Homeomorph.Set.univ X).symm.contractibleSpace
  obtain ⟨b,⟨H⟩⟩:=id_nullhomotopic X
  obtain ⟨G,dG⟩:=the_actual_subspaces_top_second_cycle_pays_the_same_contractible_rooms_genuine_relative_third_generator U b H S
  refine ⟨G.cycle,?_,?_⟩
  · change originalStandardDegreeBoundary X 2 G.cycle∈originalChainIn U 2
    rw [original_standard_degree_boundary_three_is_the_same_native_boundary]
    exact G.closed
  · intro p hp
    let V := ({p}ᶜ : Set X)
    have pi (x : U) : x.val∈V := fun e=>x.property (e.symm ▸ hp)
    let i : C(U,V) := ⟨fun x=>⟨x.val,pi x⟩,continuous_subtype_val.subtype_mk pi⟩
    let j : C(V,X) := ⟨Subtype.val,continuous_subtype_val⟩
    obtain ⟨Ap,apRead⟩:=the_complement_of_a_true_bounded_convex_spatial_support_deforms_onto_its_own_round_angular_link A cvx p hp R rp (contained p hp)
    have pp : p∈({p}:Set X) := mem_singleton _
    have incl : ({p}:Set X)⊆Metric.ball p R := singleton_subset_iff.mpr (Metric.mem_ball_self rp)
    obtain ⟨Bp,bpRead⟩:=the_complement_of_a_true_bounded_convex_spatial_support_deforms_onto_its_own_round_angular_link
      ({p}:Set X) (convex_singleton p) p pp R rp incl
    have read : Bp.toFun.comp i=Ap.toFun := by
      apply ContinuousMap.ext
      intro z
      apply Subtype.ext
      change (Bp.toFun (i z)).val=(Ap.toFun z).val
      rw [bpRead,apRead]
      rfl
    have ji : j.comp i=u := rfl
    rintro ⟨w,t,ht⟩
    change nativeSubspacePush V 3 t=G.cycle+originalStandardDegreeBoundary X 3 w at ht
    have fill : nativeDel3 V t=nativeChainPush i 2 S.cycle := by
      apply nativeChainPush_injective j Subtype.val_injective 2
      have back : nativeChainPush j 2 (nativeChainPush i 2 S.cycle)=nativeChainPush u 2 S.cycle := by
        change ((nativeChainPush j 2).comp (nativeChainPush i 2)) S.cycle=_
        rw [←actual_native_singular_chain_push_preserves_the_identical_continuous_composition,ji]
      rw [←nativeDel3_push,back]
      change nativeDel3 X (nativeSubspacePush V 3 t)=nativeSubspacePush U 2 S.cycle
      rw [ht,map_add,every_actual_two_successive_degree_four_to_two_boundary_is_zero,add_zero,dG]
    apply a_genuine_homotopy_equivalence_keeps_the_original_actual_nonbounding_two_cycle_nonbounding Ap S
    refine ⟨nativeChainPush Bp.toFun 3 t,?_⟩
    rw [nativeDel3_push,fill]
    change ((nativeChainPush Bp.toFun 2).comp (nativeChainPush i 2)) S.cycle=_
    rw [←actual_native_singular_chain_push_preserves_the_identical_continuous_composition,read]

#print axioms one_actual_bounded_convex_cartesian_support_has_a_genuine_relative_top_orientation_nonbounding_at_every_point_of_that_same_support
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
