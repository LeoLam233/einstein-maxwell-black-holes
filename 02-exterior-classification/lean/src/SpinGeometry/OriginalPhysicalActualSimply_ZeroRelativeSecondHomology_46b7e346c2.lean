import C30RSeatSpin.OriginalPhysicalActualThreeDimensionalOrbitCarrierOwnsItsGlobalRelativeFundamentalCycle
import C30RSeatSpin.OriginalPhysicalLocalRelativeFillersHaveOneGaugeOnTheActualSimplyConnectedCompactCore
import C30RSeatSpin.OriginalPhysicalActualCompactRelativeSecondFillingsAssembleOnTheSameFiniteOriginalCover
import C30RSeatSpin.OriginalPhysicalTrueBoundaryOneCyclesFillOnTheirOwnSpheresAndExteriorClampsToThem

/-! C30R L4493–4505, the exact original mod-two relative second
singular homology. The local affine spaces of relative three-chain
fillers glue on the same simply connected compact core. On its
original spherical boundary a true one-cycle can first be filled
within the boundary itself; this lets the genuine original clamp
carry the resulting ambient relative filling back to the same pair. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology CategoryTheory Limits
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [ChartedSpace SpaceModel X]

theorem the_original_three_dimensional_orbit_carrier_has_zero_relative_second_group_on_its_actual_simply_connected_compact_support
    (A : Set X) [LocallyPathConnectedSpace A] [SimplyConnectedSpace A]
    (Ac : IsCompact A) :
    OriginalActualRelativeDegreeAllBound Aᶜ 1 := by
  obtain ⟨ω,orient⟩:=
    one_genuine_global_relative_fundamental_cycle_exists_on_every_true_compact_support_of_the_original_three_dimensional_orbit_carrier A Ac
  have localGroups (p : X) :
      Nonempty (OriginalRelativeThirdGenerator ({p}ᶜ : Set X)) ∧
      IsZero (originalRelativeSingularH2 ({p}ᶜ : Set X)) := by
    let e := chartAt SpaceModel p
    obtain ⟨U,Uo,hU,r,rp,χ,hχ⟩:=one_actual_open_cartesian_chart_at_a_true_center_owns_its_own_real_ball_room
      e p (mem_chart_source SpaceModel p)
    exact ⟨the_actual_local_cartesian_room_gives_the_same_original_puncture_its_genuine_relative_orientation_generator
      U Uo p hU (e p) r rp χ hχ,
      the_actual_local_cartesian_room_computes_the_original_relative_second_group_at_its_same_physical_point
        U Uo p hU (e p) r rp χ hχ⟩
  intro z hz
  have loc (p : A) : originalActualRelativeDegreeNull ({p.val}ᶜ : Set X) 1 z := by
    let B : Set X := ({p.val} : Set X)ᶜ
    have nested : Aᶜ⊆B := compl_subset_compl.mpr (singleton_subset_iff.mpr p.property)
    have hB := original_actual_relative_cycle_is_preserved_on_a_larger_true_relative_subspace nested 1 z hz
    change originalStandardDegreeBoundary X 1 z∈originalChainIn B 1 at hB
    rw [original_standard_degree_boundary_two_is_the_same_native_boundary] at hB
    have ext := (actual_second_relative_singular_homology_vanishes_iff_its_unchanged_low_degree_native_complex_is_exact B).1
      (localGroups p.val).2
    obtain ⟨u,hu⟩:=(original_relative_two_exactness_iff_all_its_actual_relative_two_cycles_bound B).1 ext z hB
    refine ⟨u,?_⟩
    change z+originalStandardDegreeBoundary X 2 u∈originalChainIn B 2
    rwa [original_standard_degree_boundary_three_is_the_same_native_boundary]
  obtain ⟨V,g,pay,agrees⟩:=
    one_genuine_relative_second_cycle_has_compatible_actual_three_fillings_on_true_rooms_of_its_original_simply_connected_support
      A z ω orient (fun p=>(localGroups p.val).1) loc
  exact a_genuine_relative_second_cycle_with_matching_actual_open_fillers_bounds_on_the_same_original_compact_support
    A Ac
    (fun D dc=>all_true_compact_supports_in_the_original_euclidean_charted_carrier_have_genuine_higher_relative_vanishing D dc 0)
    z hz V g pay agrees

private theorem nativeSecondCut_add_self {Z : Type*} [TopologicalSpace Z]
    (n : ℕ) (z : NativeChain Z n) : z+z=0 := by
  ext x
  exact (show ∀ q : ZMod 2,q+q=0 by decide) _

theorem the_same_original_compact_cut_with_its_own_spherical_boundary_has_zero_true_relative_second_singular_homology
    [SimplyConnectedSpace X]
    {Y I : Type*} [TopologicalSpace Y] [CompactSpace Y] [SimplyConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
    (C : I→ActualTopologicalProductCollar X Y) (b : I→ℝ) (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) (J : Finset I)
    (actualCompact : IsCompact (actualCollarTruncationCore C b J)) :
    IsZero (originalRelativeSingularH2 (nativeActualCoreBoundary C b J)) := by
  let S := actualCollarTruncationCore C b J
  let K := Set.Elem S
  let D : Set K := nativeActualCoreBoundary C b J
  let inc : C(K,X) := ⟨Subtype.val,continuous_subtype_val⟩
  letI : ChartedSpace (EuclideanHalfSpace 3) K := actualNativeCoreHalfChartedSpace C b hb sep J
  letI : LocallyPathConnectedSpace K := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) K
  letI : SimplyConnectedSpace K := actual_finite_physical_collars_keep_truncation_simply_connected C b hb sep J
  have ambient : OriginalActualRelativeDegreeAllBound Sᶜ 1 :=
    the_original_three_dimensional_orbit_carrier_has_zero_relative_second_group_on_its_actual_simply_connected_compact_support S actualCompact
  obtain ⟨r,rFix,hit⟩:=
    the_actual_simultaneous_clamp_of_the_original_finite_cut_fixes_the_whole_cut_and_sends_its_strict_exterior_back_to_its_own_physical_boundary
      C b hb sep J
  let j : C(D,K) := ⟨Subtype.val,continuous_subtype_val⟩
  have ri : r.comp inc=ContinuousMap.id K := by apply ContinuousMap.ext; intro x; exact rFix x
  apply (actual_second_relative_singular_homology_vanishes_iff_its_unchanged_low_degree_native_complex_is_exact D).2
  apply (original_relative_two_exactness_iff_all_its_actual_relative_two_cycles_bound D).2
  intro z hz
  obtain ⟨u,hu⟩:=hz
  change nativeChainPush j 1 u=nativeDel2 K z at hu
  have uclosed : nativeDel1 D u=0 := by
    have inject : Injective (originalNativeVertexPush j) := original_actual_vertex_push_is_injective_when_same_point_map_is_injective j Subtype.val_injective
    apply inject
    rw [←original_true_one_boundary_pays_its_same_actual_two_endpoint_push,hu,nativeDel1_del2,map_zero]
  obtain ⟨v,hv⟩:=every_actual_one_cycle_of_the_same_original_finite_boundary_bounds_on_its_own_original_spheres C b hb sep J u uclosed
  let z₀ : NativeChain K 2 := z+nativeChainPush j 2 v
  have abs : nativeDel2 K z₀=0 := by
    change nativeDel2 K (z+nativeChainPush j 2 v)=0
    rw [map_add,nativeDel2_push,hv,hu,nativeSecondCut_add_self]
  let Z := nativeChainPush inc 2 z₀
  have zc : originalActualRelativeDegreeCycle Sᶜ 1 Z := by
    change originalStandardDegreeBoundary X 1 Z∈_
    rw [original_standard_degree_boundary_two_is_the_same_native_boundary]
    change nativeDel2 X (nativeChainPush inc 2 z₀)∈_
    rw [nativeDel2_push,abs,map_zero]
    exact (originalChainIn Sᶜ 1).zero_mem
  have out := ambient Z zc
  have back := original_true_pair_push_preserves_actual_relative_fillings r Sᶜ D hit 1 Z out
  have rpush : nativeChainPush r 2 Z=z₀ := by
    change nativeChainPush r 2 (nativeChainPush inc 2 z₀)=z₀
    have mapId : (nativeChainPush r 2).comp (nativeChainPush inc 2)=LinearMap.id := by
      apply Finsupp.lhom_ext
      intro s k
      have sk : Finsupp.single s k=k • nativeGenerator s := by simp [nativeGenerator,Finsupp.smul_single]
      rw [sk,map_smul,map_smul]
      congr 1
      simp only [LinearMap.comp_apply,nativeChainPush_on_generator,LinearMap.id_apply]
      simp only [←ContinuousMap.comp_assoc,ri,ContinuousMap.id_comp]
    exact LinearMap.congr_fun mapId z₀
  rw [rpush] at back
  obtain ⟨w,hw⟩:=back
  refine ⟨w,?_⟩
  change z₀+originalStandardDegreeBoundary K 2 w∈originalChainIn D 2 at hw
  rw [original_standard_degree_boundary_three_is_the_same_native_boundary] at hw
  have vsub : nativeChainPush j 2 v∈originalChainIn D 2 := ⟨v,rfl⟩
  have h := (originalChainIn D 2).add_mem hw vsub
  change (z+nativeChainPush j 2 v+nativeDel3 K w)+nativeChainPush j 2 v∈_ at h
  have noV : (z+nativeChainPush j 2 v+nativeDel3 K w)+nativeChainPush j 2 v=z+nativeDel3 K w := by
    calc
      _=(nativeChainPush j 2 v+nativeChainPush j 2 v)+(z+nativeDel3 K w) := by ac_rfl
      _=_ := by rw [nativeSecondCut_add_self,zero_add]
  rwa [noV] at h

#print axioms the_original_three_dimensional_orbit_carrier_has_zero_relative_second_group_on_its_actual_simply_connected_compact_support
#print axioms the_same_original_compact_cut_with_its_own_spherical_boundary_has_zero_true_relative_second_singular_homology
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
