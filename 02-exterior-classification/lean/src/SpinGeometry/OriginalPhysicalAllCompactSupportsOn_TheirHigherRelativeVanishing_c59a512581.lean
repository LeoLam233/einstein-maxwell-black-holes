import C30RSeatSpin.OriginalPhysicalEveryCompactCartesianSupportHasGenuineHigherRelativeVanishing
import C30RSeatSpin.OriginalPhysicalCompactCutPaysItsTrueLocalOrientationOnEveryInteriorPoint

/-! Above the physical dimension three, any genuine relative class
supported on a compact subset of the actual orbit space vanishes.
The actual chart transport only reads that same physical support, and
a finite compact cover passes the true excision/Mayer–Vietoris step. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Metric Convexity Tod4 Topology
open scoped Topology Manifold
noncomputable section
set_option autoImplicit false

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

open Lean in
macro "pinnedPhysicalCoreChartChainProof%" last:ident : term => do
  let mod := Name.num `_private.C30RSeatSpin.OriginalPhysicalCompactCutPaysItsTrueLocalOrientationOnEveryInteriorPoint 0
  let ns := `EMClassification.Tod3.SpinObstruction.C30RSeatSpin
  pure (mkCIdent (mod ++ ns ++ last.getId))

private theorem originalCompactChartSupportDoubleZero {n : ℕ} (z : NativeChain X n) : z+z=0 := by
  ext p
  exact (show ∀ c : ZMod 2,c+c=0 by decide) _

theorem actual_relative_higher_vanishing_transports_through_a_genuine_homeomorphism_of_the_same_pairs
    (h : X ≃ₜ Y) (A : Set X) (B : Set Y) (ab : MapsTo h A B) (ba : MapsTo h.symm B A)
    (n : ℕ) (all : OriginalActualRelativeDegreeAllBound A n) :
    OriginalActualRelativeDegreeAllBound B n := by
  intro z hz
  let f : C(X,Y) := ⟨h,h.continuous⟩
  let g : C(Y,X) := ⟨h.symm,h.symm.continuous⟩
  have hg : f.comp g=ContinuousMap.id Y := by
    apply ContinuousMap.ext
    intro x
    exact h.apply_symm_apply x
  let v := nativeChainPush g (n+1) z
  have cl : originalActualRelativeDegreeCycle A n v := by
    change originalStandardDegreeBoundary X n (nativeChainPush g (n+1) z)∈_
    rw [(pinnedPhysicalCoreChartChainProof% originalSameDegreeBoundaryCrossUniversePush)]
    exact an_actual_continuous_pair_map_pushes_the_same_chain_into_its_true_relative_subspace g B A ba n _ hz
  obtain ⟨w,hw⟩:=all v cl
  have P := an_actual_continuous_pair_map_pushes_the_same_chain_into_its_true_relative_subspace f A B ab (n+1) _ hw
  change nativeChainPush f (n+1) (v+originalStandardDegreeBoundary X (n+1) w)∈_ at P
  rw [map_add,←(pinnedPhysicalCoreChartChainProof% originalSameDegreeBoundaryCrossUniversePush)] at P
  change nativeChainPush f (n+1) (nativeChainPush g (n+1) z)+_∈_ at P
  have back : nativeChainPush f (n+1) (nativeChainPush g (n+1) z)=z := by
    change ((nativeChainPush f (n+1)).comp (nativeChainPush g (n+1))) z=_
    rw [←(pinnedPhysicalCoreChartChainProof% nativeOriginalCrossUniversePushComposition),hg,
      (pinnedOriginalContractionProof% actual_original_native_id_acts_on_the_same_chain)]
  rw [back] at P
  exact ⟨nativeChainPush f (n+2) w,P⟩

theorem actual_relative_higher_vanishing_is_identical_before_and_after_true_closed_excision
    (A Z : Set X) (closed : IsClosed Z) (within : Z⊆interior A) (n : ℕ) :
    OriginalActualRelativeDegreeAllBound A n ↔
      OriginalActualRelativeDegreeAllBound (Subtype.val ⁻¹' A : Set (Zᶜ : Set X)) n := by
  let U := Zᶜ
  let A₀ : Set U := Subtype.val ⁻¹' A
  let i : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩
  constructor
  · intro all z hz
    have cl : originalActualRelativeDegreeCycle A n (nativeSubspacePush U (n+1) z) := by
      change originalStandardDegreeBoundary X n (nativeChainPush i (n+1) z)∈_
      rw [original_standard_degree_boundary_pushes_each_same_real_face]
      exact original_subspace_membership_ascends_into_the_same_ambient_space U A _ hz
    exact (an_actual_relative_positive_degree_cycle_bounds_in_the_excision_subspace_if_and_only_if_it_bounds_in_the_original_pair A Z closed within n z hz).2
      (all _ cl)
  · intro all z hz
    obtain ⟨s,hs,w,hw⟩:=every_actual_relative_positive_degree_class_has_a_genuine_representative_away_from_each_excisable_closed_subspace A Z closed within n z hz
    have bnd := (an_actual_relative_positive_degree_cycle_bounds_in_the_excision_subspace_if_and_only_if_it_bounds_in_the_original_pair A Z closed within n s hs).1
      (all s hs)
    obtain ⟨t,ht⟩:=bnd
    let C := nativeSubspacePush U (n+1) s
    let a := originalStandardDegreeBoundary X (n+1) w
    let d := originalStandardDegreeBoundary X (n+1) t
    have e : (z+C+a)+(C+d)=z+(a+d) := by
      calc
        _=(C+C)+(z+(a+d)) := by ac_rfl
        _=_ := by rw [originalCompactChartSupportDoubleZero,zero_add]
    refine ⟨w+t,?_⟩
    change z+originalStandardDegreeBoundary X (n+1) (w+t)∈_
    rw [map_add]
    change z+(a+d)∈_
    rw [←e]
    exact (originalChainIn A (n+1)).add_mem hw ht

def OriginalPhysicalSupportFitsActualEuclideanRoom (A : Set X) : Prop :=
  ∃ (U : Set X) (_ : IsOpen U) (V : Set SpaceModel) (_ : IsOpen V) (_ : U ≃ₜ V),A⊆U

theorem a_true_compact_support_in_one_of_its_actually_registered_euclidean_rooms_has_the_same_original_higher_relative_vanishing
    [T2Space X] (A : Set X) (ac : IsCompact A) (room : OriginalPhysicalSupportFitsActualEuclideanRoom A) :
    OriginalHigherRelativeSupportsVanishInThreeDimensions A := by
  obtain ⟨U,Uo,V,Vo,χ,sub⟩:=room
  let CZ := Uᶜ
  let DZ := Vᶜ
  let C := CZᶜ
  let D := DZᶜ
  let E : C ≃ₜ D := (Homeomorph.setCongr (compl_compl U)).trans (χ.trans (Homeomorph.setCongr (compl_compl V).symm))
  have Tin (x : A) : x.val∈C := by
    change x.val∈Uᶜᶜ
    rw [compl_compl]
    exact sub x.property
  let T (x : A) : C := ⟨x.val,Tin x⟩
  have Tc : Continuous T := continuous_subtype_val.subtype_mk Tin
  let K : Set SpaceModel := range (fun x : A => (E (T x)).val)
  letI : CompactSpace A := isCompact_iff_compactSpace.mp ac
  have kc : IsCompact K := isCompact_range (continuous_subtype_val.comp (E.continuous.comp Tc))
  have kv : K⊆V := by
    rintro x ⟨p,rfl⟩
    have h : (E (T p)).val∈Vᶜᶜ := (E (T p)).property
    rwa [compl_compl] at h
  let B : Set C := Subtype.val ⁻¹' Aᶜ
  let B' : Set D := Subtype.val ⁻¹' Kᶜ
  have fwd : MapsTo E B B' := by
    intro x hx ys
    obtain ⟨a,ha⟩:=ys
    have eq : E (T a)=E x := Subtype.ext ha
    exact hx ((congrArg Subtype.val (E.injective eq)).symm ▸ a.property)
  have back : MapsTo E.symm B' B := by
    intro y hy yn
    let a : A := ⟨(E.symm y).val,yn⟩
    have e : T a=E.symm y := Subtype.ext rfl
    apply hy
    refine ⟨a,?_⟩
    change (E (T a)).val=y.val
    exact congrArg (fun q : D=>q.val) ((congrArg E e).trans (E.apply_symm_apply y))
  have CZin : CZ⊆interior (Aᶜ : Set X) := by
    rw [ac.isClosed.isOpen_compl.interior_eq]
    exact compl_subset_compl.mpr sub
  have DZin : DZ⊆interior (Kᶜ : Set SpaceModel) := by
    rw [kc.isClosed.isOpen_compl.interior_eq]
    exact compl_subset_compl.mpr kv
  intro n
  have eu := the_same_actual_cartesian_space_has_higher_relative_vanishing_on_every_one_of_its_real_compact_supports K kc n
  have Dp := (actual_relative_higher_vanishing_is_identical_before_and_after_true_closed_excision Kᶜ DZ Vo.isClosed_compl DZin (n+3)).1 eu
  have Cp := actual_relative_higher_vanishing_transports_through_a_genuine_homeomorphism_of_the_same_pairs E.symm B' B back fwd (n+3) Dp
  exact (actual_relative_higher_vanishing_is_identical_before_and_after_true_closed_excision Aᶜ CZ Uo.isClosed_compl CZin (n+3)).2 Cp

theorem all_true_compact_supports_in_the_original_euclidean_charted_carrier_have_genuine_higher_relative_vanishing
    [T2Space X] [LocallyCompactSpace X] [ChartedSpace SpaceModel X]
    (A : Set X) (ac : IsCompact A) : OriginalHigherRelativeSupportsVanishInThreeDimensions A := by
  classical
  have atPatch (p : A) : ∃ K : Set X,IsCompact K ∧ p.val∈interior K∧OriginalPhysicalSupportFitsActualEuclideanRoom K := by
    let χ := chartAt SpaceModel p.val
    have source : p.val∈χ.source := mem_chart_source SpaceModel p.val
    obtain ⟨K,Kn,Ksub,Kc⟩:=local_compact_nhds (χ.open_source.mem_nhds source)
    exact ⟨K,Kc,mem_interior_iff_mem_nhds.mpr Kn,χ.source,χ.open_source,χ.target,χ.open_target,χ.toHomeomorphSourceTarget,Ksub⟩
  choose K hK using atPatch
  let C (p : A) := K p∩A
  have cc (p : A) : IsCompact (C p) := (hK p).1.inter_right ac.isClosed
  have fit_sub {P Q : Set X} (h : P⊆Q) (fit : OriginalPhysicalSupportFitsActualEuclideanRoom Q) :
      OriginalPhysicalSupportFitsActualEuclideanRoom P := by
    obtain ⟨U,Uo,V,Vo,χ,inc⟩:=fit
    exact ⟨U,Uo,V,Vo,χ,h.trans inc⟩
  have fit (p : A) : OriginalPhysicalSupportFitsActualEuclideanRoom (C p) :=
    fit_sub Set.inter_subset_left (hK p).2.2
  have cover : A⊆⋃ p : A,interior (K p) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,(hK ⟨x,hx⟩).2.1⟩
  obtain ⟨F,hF⟩:=ac.elim_finite_subcover (fun p : A=>interior (K p)) (fun _=>isOpen_interior) cover
  have eq : F.sup C=A := by
    apply le_antisymm
    · exact Finset.sup_le (fun _ _=>Set.inter_subset_right)
    · intro x hx
      obtain ⟨p,h⟩:=mem_iUnion.mp (hF hx)
      obtain ⟨k,kp⟩:=mem_iUnion.mp h
      exact (show C p⊆F.sup C from Finset.le_sup k) ⟨interior_subset kp,hx⟩
  rw [←eq]
  exact higher_vanishing_of_actual_compact_supports_closed_under_compact_intersections_pays_their_true_finite_union
    OriginalPhysicalSupportFitsActualEuclideanRoom
    (fun _ _ _ _ f _=>fit_sub Set.inter_subset_left f)
    a_true_compact_support_in_one_of_its_actually_registered_euclidean_rooms_has_the_same_original_higher_relative_vanishing
    F C cc fit

#print axioms actual_relative_higher_vanishing_is_identical_before_and_after_true_closed_excision
#print axioms a_true_compact_support_in_one_of_its_actually_registered_euclidean_rooms_has_the_same_original_higher_relative_vanishing
#print axioms all_true_compact_supports_in_the_original_euclidean_charted_carrier_have_genuine_higher_relative_vanishing
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
