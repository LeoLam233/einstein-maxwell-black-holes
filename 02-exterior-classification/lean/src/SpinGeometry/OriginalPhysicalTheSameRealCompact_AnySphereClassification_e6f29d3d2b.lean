import C30RSeatSpin.OriginalPhysicalAnyOriginalCompactCoreBoundaryHasItsTrueFirstCycleFillingsBeforeRecognizingItsAngularSurfaces

/-!
The spherical identification is not needed for the original cut's
mod-two boundary generation. The literal outward section and original
clamp identify an actual boundary cycle with its own exterior cycle.
The relative filling from the ambient three-dimensional carrier then
comes back under the same clamp. This part of the spin argument uses
neither triangulation nor simple connectivity of a boundary face.
-/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Topology Tod4 SpinClifford PairedGeometry RestHarmonic SpatialChartCovariance
open CategoryTheory Limits
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9800000

universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [ChartedSpace SpaceModel X] [SimplyConnectedSpace X]

private theorem original_pair_self_add_degree_two {P : Type*} [TopologicalSpace P]
    {n : ℕ} (c : NativeChain P n) : c+c=0 := by
  ext x
  exact (show ∀ a : ZMod 2,a+a=0 by decide) _

theorem the_actual_compact_pair_has_its_relative_second_vanishing_from_its_own_boundary_fillings_and_unchanged_exterior_clamp
    (S : Set X) [LocallyPathConnectedSpace S] [SimplyConnectedSpace S]
    (Sc : IsCompact S) (B : Set S)
    (r : C(X,S)) (rFix : ∀x : S,r x.val=x) (returns : MapsTo r Sᶜ B)
    (fill : ∀ z : NativeChain B 1,nativeDel1 B z=0→∃ v : NativeChain B 2,nativeDel2 B v=z) :
    IsZero (originalRelativeSingularH2 B) := by
  let inc : C(S,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let j : C(B,S) := ⟨Subtype.val,continuous_subtype_val⟩
  have ambient : OriginalActualRelativeDegreeAllBound Sᶜ 1 :=
    the_original_three_dimensional_orbit_carrier_has_zero_relative_second_group_on_its_actual_simply_connected_compact_support S Sc
  have ri : r.comp inc=ContinuousMap.id S := by
    apply ContinuousMap.ext
    intro x
    exact rFix x
  apply (actual_second_relative_singular_homology_vanishes_iff_its_unchanged_low_degree_native_complex_is_exact B).2
  apply (original_relative_two_exactness_iff_all_its_actual_relative_two_cycles_bound B).2
  intro z hz
  obtain ⟨w,hw⟩ := hz
  change nativeChainPush j 1 w=nativeDel2 S z at hw
  have wc : nativeDel1 B w=0 := by
    apply original_actual_vertex_push_is_injective_when_same_point_map_is_injective j Subtype.val_injective
    rw [←original_true_one_boundary_pays_its_same_actual_two_endpoint_push,hw,nativeDel1_del2,map_zero]
  obtain ⟨a,ha⟩ := fill w wc
  let z₀ : NativeChain S 2 := z+nativeChainPush j 2 a
  have zc : nativeDel2 S z₀=0 := by
    change nativeDel2 S (z+nativeChainPush j 2 a)=0
    rw [map_add,nativeDel2_push,ha,hw,original_pair_self_add_degree_two]
  let c := nativeChainPush inc 2 z₀
  have cycle : originalActualRelativeDegreeCycle Sᶜ 1 c := by
    change originalStandardDegreeBoundary X 1 c∈_
    rw [original_standard_degree_boundary_two_is_the_same_native_boundary]
    change nativeDel2 X (nativeChainPush inc 2 z₀)∈_
    rw [nativeDel2_push,zc,map_zero]
    exact (originalChainIn Sᶜ 1).zero_mem
  have rb := original_true_pair_push_preserves_actual_relative_fillings r Sᶜ B returns 1 c (ambient c cycle)
  have mapId : (nativeChainPush r 2).comp (nativeChainPush inc 2)=LinearMap.id := by
    apply Finsupp.lhom_ext
    intro p k
    have a : Finsupp.single p k=k • nativeGenerator p := by simp [nativeGenerator,Finsupp.smul_single]
    rw [a,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,nativeChainPush_on_generator,LinearMap.id_apply,
      ←ContinuousMap.comp_assoc,ri,ContinuousMap.id_comp]
  have ret : nativeChainPush r 2 c=z₀ := LinearMap.congr_fun mapId z₀
  rw [ret] at rb
  obtain ⟨g,hg⟩ := rb
  refine ⟨g,?_⟩
  change z₀+originalStandardDegreeBoundary S 2 g∈originalChainIn B 2 at hg
  rw [original_standard_degree_boundary_three_is_the_same_native_boundary] at hg
  have b : nativeChainPush j 2 a∈originalChainIn B 2 := ⟨a,rfl⟩
  have sum := (originalChainIn B 2).add_mem hg b
  change (z+nativeChainPush j 2 a+nativeDel3 S g)+nativeChainPush j 2 a∈_ at sum
  have cxl : (z+nativeChainPush j 2 a+nativeDel3 S g)+nativeChainPush j 2 a=z+nativeDel3 S g := by
    calc
      _=(nativeChainPush j 2 a+nativeChainPush j 2 a)+(z+nativeDel3 S g) := by ac_rfl
      _=_ := by rw [original_pair_self_add_degree_two,zero_add]
  rwa [cxl] at sum

theorem the_actual_finite_original_cut_has_zero_relative_second_group_and_its_unchanged_boundary_generates_all_absolute_second_classes_before_sphere_recognition
    {Y I : Type*} [TopologicalSpace Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
    (C : I→ActualTopologicalProductCollar X Y) (b : I→ℝ) (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) (J : Finset I)
    (actualCompact : IsCompact (actualCollarTruncationCore C b J)) :
    let K := Set.Elem (actualCollarTruncationCore C b J)
    let B := nativeActualCoreBoundary C b J
    IsZero (originalRelativeSingularH2 B) ∧
      ∀ z : NativeChain K 2,nativeDel2 K z=0→
        ∃ (u : NativeChain B 2) (w : NativeChain K 3),nativeDel2 B u=0 ∧
          z=nativeSubspacePush B 2 u+nativeDel3 K w := by
  intro K B
  let S := actualCollarTruncationCore C b J
  letI : ChartedSpace (EuclideanHalfSpace 3) K := actualNativeCoreHalfChartedSpace C b hb sep J
  letI : LocallyPathConnectedSpace K := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) K
  letI : SimplyConnectedSpace K := actual_finite_physical_collars_keep_truncation_simply_connected C b hb sep J
  obtain ⟨r,rFix,returns⟩ :=
    the_actual_simultaneous_clamp_of_the_original_finite_cut_fixes_the_whole_cut_and_sends_its_strict_exterior_back_to_its_own_physical_boundary
      C b hb sep J
  have boundary (z : NativeChain B 1) (zc : nativeDel1 B z=0) :
      ∃ v : NativeChain B 2,nativeDel2 B v=z :=
    every_true_boundary_one_cycle_of_the_same_original_finite_truncation_bounds_before_assuming_its_original_angular_manifold_is_a_sphere
      C b hb sep J actualCompact z zc
  have rel : IsZero (originalRelativeSingularH2 B) :=
    the_actual_compact_pair_has_its_relative_second_vanishing_from_its_own_boundary_fillings_and_unchanged_exterior_clamp
      S actualCompact B r rFix returns boundary
  refine ⟨rel,?_⟩
  intro z hz
  have h := (actual_second_relative_singular_homology_vanishes_iff_its_unchanged_low_degree_native_complex_is_exact B).1 rel
  obtain ⟨u,uc,w,eq⟩:=native_boundary_cycles_cover_absolute_two_classes_of_the_same_pair B h z hz
  exact ⟨u,w,uc,eq⟩

#print axioms the_actual_compact_pair_has_its_relative_second_vanishing_from_its_own_boundary_fillings_and_unchanged_exterior_clamp
#print axioms the_actual_finite_original_cut_has_zero_relative_second_group_and_its_unchanged_boundary_generates_all_absolute_second_classes_before_sphere_recognition
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
