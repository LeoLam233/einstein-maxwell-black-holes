import C30RSeatSpin.OriginalPhysicalFiniteCompactSupportsGlueOneGenuineGlobalOrientationClass

/-! Exact functoriality and excision of the physical top orientation on
the same compact support. A chosen local nonzero class is transported
only by the actual pair inclusions and by the actual chart maps. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Topology Metric
open scoped Topology
noncomputable section
set_option autoImplicit false

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

open Lean in
macro "pinnedCoreOrientationSubspaceCrossProof%" last:ident : term => do
  let mod := Name.num `_private.C30RSeatSpin.OriginalPhysicalCompactCutPaysItsTrueLocalOrientationOnEveryInteriorPoint 0
  let ns := `EMClassification.Tod3.SpinObstruction.C30RSeatSpin
  pure (mkCIdent (mod ++ ns ++ last.getId))

theorem original_true_pair_push_preserves_actual_relative_cycles
    (f : C(X,Y)) (B : Set X) (D : Set Y) (hit : MapsTo f B D) (n : ℕ) (z : NativeChain X (n+1))
    (hz : originalActualRelativeDegreeCycle B n z) :
    originalActualRelativeDegreeCycle D n (nativeChainPush f (n+1) z) := by
  change originalStandardDegreeBoundary Y n (nativeChainPush f (n+1) z)∈_
  rw [(pinnedCoreOrientationSubspaceCrossProof% originalSameDegreeBoundaryCrossUniversePush)]
  exact an_actual_continuous_pair_map_pushes_the_same_chain_into_its_true_relative_subspace f B D hit n _ hz

theorem original_true_pair_push_preserves_actual_relative_fillings
    (f : C(X,Y)) (B : Set X) (D : Set Y) (hit : MapsTo f B D) (n : ℕ) (z : NativeChain X (n+1))
    (hz : originalActualRelativeDegreeNull B n z) :
    originalActualRelativeDegreeNull D n (nativeChainPush f (n+1) z) := by
  obtain ⟨w,hw⟩:=hz
  refine ⟨nativeChainPush f (n+2) w,?_⟩
  change nativeChainPush f (n+1) z+originalStandardDegreeBoundary Y (n+1) (nativeChainPush f (n+2) w)∈_
  rw [(pinnedCoreOrientationSubspaceCrossProof% originalSameDegreeBoundaryCrossUniversePush),←map_add]
  exact an_actual_continuous_pair_map_pushes_the_same_chain_into_its_true_relative_subspace f B D hit (n+1) _ hw

theorem an_actual_homeomorphism_carries_the_same_top_orientation_at_all_points_of_its_true_support
    (E : X ≃ₜ Y) (A : Set X) (B : Set Y) (fwd : MapsTo E A B) (back : MapsTo E.symm B A)
    (z : NativeChain X 3) (hz : OriginalPhysicalTopOrientationOn A z) :
    OriginalPhysicalTopOrientationOn B (nativeChainPush (⟨E,E.continuous⟩ : C(X,Y)) 3 z) := by
  let f : C(X,Y) := ⟨E,E.continuous⟩
  let g : C(Y,X) := ⟨E.symm,E.symm.continuous⟩
  have gf : g.comp f=ContinuousMap.id X := by apply ContinuousMap.ext; intro x; exact E.symm_apply_apply x
  have fc : MapsTo f Aᶜ Bᶜ := by
    intro p hp fp
    apply hp
    have h := back fp
    change E.symm (E p)∈A at h
    simpa only [E.symm_apply_apply] using h
  refine ⟨original_true_pair_push_preserves_actual_relative_cycles f Aᶜ Bᶜ fc 2 z hz.1,?_⟩
  intro q bq null
  let p := E.symm q
  have gp : MapsTo g ({q}ᶜ : Set Y) ({p}ᶜ : Set X) := by
    intro y hy h
    exact hy (E.symm.injective h)
  have r := original_true_pair_push_preserves_actual_relative_fillings g ({q}ᶜ : Set Y) ({p}ᶜ : Set X) gp 2 _ null
  have eq : nativeChainPush g 3 (nativeChainPush f 3 z)=z := by
    change ((nativeChainPush g 3).comp (nativeChainPush f 3)) z=_
    rw [←(pinnedCoreOrientationSubspaceCrossProof% nativeOriginalCrossUniversePushComposition),gf,
      (pinnedOriginalContractionProof% actual_original_native_id_acts_on_the_same_chain)]
  rw [eq] at r
  exact hz.2 p (back bq) r

private theorem originalTopPhysicalExcisionDoubleZero {n : ℕ} (z : NativeChain X n) : z+z=0 := by
  ext p
  exact (show ∀f : ZMod 2,f+f=0 by decide) _

theorem the_same_original_top_orientation_on_a_closed_support_can_be_read_in_its_actual_supplied_open_room_and_back
    [T2Space X] (A : Set X) (ac : IsClosed A) (Z : Set X) (cl : IsClosed Z)
    (fit : A⊆(Zᶜ : Set X)) :
    (∃ z : NativeChain X 3,OriginalPhysicalTopOrientationOn A z) ↔
      (∃ z : NativeChain (Zᶜ : Set X) 3,OriginalPhysicalTopOrientationOn (Subtype.val ⁻¹' A : Set (Zᶜ : Set X)) z) := by
  let U := Zᶜ
  let B : Set U := Subtype.val ⁻¹' A
  let i : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩
  have ZA : Z⊆interior (Aᶜ : Set X) := by
    rw [ac.isOpen_compl.interior_eq]
    intro x xZ xa
    exact (fit xa) xZ
  have ic : MapsTo i Bᶜ Aᶜ := fun _ h=>h
  have peel (p : U) : (Subtype.val ⁻¹' ({p.val}ᶜ : Set X) : Set U)=({p}ᶜ : Set U) := by
    ext q
    change (q.val≠p.val)↔q≠p
    exact ⟨fun h e=>h (congrArg Subtype.val e),fun h e=>h (Subtype.ext e)⟩
  have pi (p : U) : MapsTo i ({p}ᶜ : Set U) ({p.val}ᶜ : Set X) := by
    intro q h
    exact fun e=>h (Subtype.ext e)
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨z,zc,w,r⟩:=every_actual_relative_positive_degree_class_has_a_genuine_representative_away_from_each_excisable_closed_subspace
      Aᶜ Z cl ZA 2 s hs.1
    let v := nativeChainPush i 3 z
    have eq : originalActualRelativeDegreeNull Aᶜ 2 (s+v) := ⟨w,r⟩
    refine ⟨z,zc,?_⟩
    intro p pB hn
    have pv : p.val∈A := pB
    have sub : ({p.val}:Set X)⊆A := singleton_subset_iff.mpr pv
    have m := original_actual_relative_filling_is_preserved_on_a_larger_true_relative_subspace
      (compl_subset_compl.mpr sub) 2 (s+v) eq
    have m' := original_true_pair_push_preserves_actual_relative_fillings i _ _ (pi p) 2 z hn
    have both := same_actual_genuine_relative_null_classes_add_in_their_unchanged_relative_set
      ({p.val}ᶜ : Set X) 2 (s+v) v m m'
    have ee : s+v+v=s := by rw [add_assoc s,originalTopPhysicalExcisionDoubleZero,add_zero]
    rw [ee] at both
    exact hs.2 p.val pv both
  · rintro ⟨z,hz⟩
    refine ⟨nativeChainPush i 3 z,original_true_pair_push_preserves_actual_relative_cycles i Bᶜ Aᶜ ic 2 z hz.1,?_⟩
    intro p hp hn
    let q : U := ⟨p,fit hp⟩
    have zclosed : originalActualRelativeDegreeCycle ({q}ᶜ : Set U) 2 z :=
      original_actual_relative_cycle_is_preserved_on_a_larger_true_relative_subspace
        (compl_subset_compl.mpr (singleton_subset_iff.mpr (show q∈B from hp))) 2 z hz.1
    have bound : Z⊆interior ({p}ᶜ : Set X) := by
      rw [isClosed_singleton.isOpen_compl.interior_eq]
      intro x xz xp
      subst x
      exact (fit hp) xz
    have cl' : originalActualRelativeDegreeCycle (Subtype.val ⁻¹' ({p}ᶜ : Set X) : Set U) 2 z := by
      rw [show (Subtype.val ⁻¹' ({p}ᶜ : Set X) : Set U)=({q}ᶜ : Set U) from peel q]
      exact zclosed
    have h := (an_actual_relative_positive_degree_cycle_bounds_in_the_excision_subspace_if_and_only_if_it_bounds_in_the_original_pair ({p}ᶜ : Set X) Z cl bound 2 z cl').2 hn
    rw [show (Subtype.val ⁻¹' ({p}ᶜ : Set X) : Set U)=({q}ᶜ : Set U) from peel q] at h
    exact hz.2 q hp h

#print axioms original_true_pair_push_preserves_actual_relative_fillings
#print axioms the_same_original_top_orientation_on_a_closed_support_can_be_read_in_its_actual_supplied_open_room_and_back
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
