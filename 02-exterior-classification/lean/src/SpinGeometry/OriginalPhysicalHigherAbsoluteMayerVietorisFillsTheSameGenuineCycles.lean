import C30RSeatSpin.OriginalPhysicalClosedExcisionPreservesEveryActualPositiveDegreeRelativeClass
import C30RSeatSpin.OriginalPhysicalContractibilityFillsEveryGenuinePositiveDegreeAbsoluteCycle

/-! Positive-degree absolute Mayer–Vietoris for the same actual finite
singular chains. It pays the higher vanishings, and in particular the
ones needed to glue relative top orientations on compact subsets of
real three-dimensional charts. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

universe u
variable {X : Type u} [TopologicalSpace X]

private theorem actualHigherOpenPairSumTwice {n : ℕ} (c : NativeChain X n) : c+c=0 := by
  ext p
  exact (show ∀r : ZMod 2,r+r=0 by decide) _

private theorem absolute_actual_empty_subspace_has_no_nonzero_singular_chain
    {n : ℕ} (z : NativeChain X n) (h : z∈originalChainIn (∅ : Set X) n) : z=0 := by
  ext p
  by_contra hn
  have hp : p∈z.support := Finsupp.mem_support_iff.mpr hn
  exact (original_support_in_actual_subspace_iff z).1 h p hp
    (Set.mem_range_self (StdSimplex.single (0 : Fin (n+1))))

theorem an_actual_supported_cycle_fills_inside_its_own_subspace_if_the_same_intrinsic_degree_homology_is_zero
    (B : Set X) (n : ℕ) (old : OriginalAllCyclesFillInActualDegree B n)
    (z : NativeChain X (n+1)) (hz : z∈originalChainIn B (n+1))
    (closed : originalStandardDegreeBoundary X n z=0) :
    ∃ w∈originalChainIn B (n+2),originalStandardDegreeBoundary X (n+1) w=z := by
  obtain ⟨s,rfl⟩:=hz
  let f : C(B,X) := ⟨Subtype.val,continuous_subtype_val⟩
  change originalStandardDegreeBoundary X n (nativeChainPush f (n+1) s)=0 at closed
  have sd : originalStandardDegreeBoundary B n s=0 := by
    apply nativeChainPush_injective f Subtype.val_injective n
    rw [map_zero,←original_standard_degree_boundary_pushes_each_same_real_face]
    exact closed
  obtain ⟨w,hw⟩:=old s sd
  refine ⟨nativeSubspacePush B (n+2) w,⟨w,rfl⟩,?_⟩
  change originalStandardDegreeBoundary X (n+1) (nativeChainPush f (n+2) w)=nativeChainPush f (n+1) s
  rw [original_standard_degree_boundary_pushes_each_same_real_face,hw]

private theorem actual_two_open_rooms_can_pay_any_one_absolute_cycle_if_the_same_intersection_pays_its_boundary
    (U V : Set X) (uo : IsOpen U) (vo : IsOpen V) (cover : U∪V=univ) (n : ℕ)
    (H₁ : OriginalAllCyclesFillInActualDegree U n) (H₂ : OriginalAllCyclesFillInActualDegree V n)
    (res : ∀ c : NativeChain X n,c∈originalChainIn (U∩V) n →
      (∃ z : NativeChain X (n+1),originalStandardDegreeBoundary X n z=c) →
      ∃ w∈originalChainIn (U∩V) (n+1),originalStandardDegreeBoundary X n w=c) :
    OriginalAllCyclesFillInActualDegree X n := by
  intro z hz
  let F := originalTwoPhysicalRooms U V
  have Fo : ∀ i,IsOpen (F i) := by
    intro i
    cases i
    · exact uo
    · exact vo
  have Fc (p : X) : ∃i,p∈F i := by
    have t : p∈U∪V := by rw [cover]; exact mem_univ _
    rcases t with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨k,hk⟩:=every_finite_original_mod_two_singular_chain_of_any_degree_subdivides_small_on_the_actual_open_cover F Fo Fc z
  let Z := originalGenuineSubdivisionIterate X (n+1) k z
  let H := originalNativeIteratedSubdivisionHomotopy X (n+1) k z
  have Zclosed : originalStandardDegreeBoundary X n Z=0 := by
    dsimp only [Z]
    rw [every_iterated_actual_subdivision_preserves_the_same_genuine_boundary,hz,map_zero]
  have HB : originalStandardDegreeBoundary X (n+1) H=z+Z := by
    have h := every_iterated_actual_subdivision_homotopy_has_the_exact_genuine_boundary n k z
    rw [hz,map_zero,add_zero] at h
    exact h
  obtain ⟨u,hu,v,hv,join⟩:=original_small_singular_chain_in_two_rooms_splits_as_two_actual_subspace_chains U V Z (hk k le_rfl)
  let a := originalStandardDegreeBoundary X n u
  let b := originalStandardDegreeBoundary X n v
  have Hjoin := congrArg (originalStandardDegreeBoundary X n) join
  rw [map_add,Zclosed] at Hjoin
  change a+b=0 at Hjoin
  have ab : a=b := by
    calc
      a=a+(b+b) := by rw [actualHigherOpenPairSumTwice,add_zero]
      _=(a+b)+b := (add_assoc a b b).symm
      _=b := by rw [Hjoin,zero_add]
  have rb : a∈originalChainIn V n := by
    rw [ab]
    exact original_genuine_boundary_stays_in_its_original_subspace V n v hv
  have r : a∈originalChainIn (U∩V) n := original_chain_inside_both
    (original_genuine_boundary_stays_in_its_original_subspace U n u hu) rb
  obtain ⟨w,hw,dw⟩:=res a r ⟨u,rfl⟩
  let P := u+w
  let Q := v+w
  have Pc : originalStandardDegreeBoundary X n P=0 := by
    dsimp only [P]
    rw [map_add,dw]
    exact actualHigherOpenPairSumTwice a
  have Qc : originalStandardDegreeBoundary X n Q=0 := by
    dsimp only [Q]
    rw [map_add,dw,ab]
    exact actualHigherOpenPairSumTwice b
  have hP : P∈originalChainIn U (n+1) :=
    (originalChainIn U (n+1)).add_mem hu (original_chain_inside_mono Set.inter_subset_left hw)
  have hQ : Q∈originalChainIn V (n+1) :=
    (originalChainIn V (n+1)).add_mem hv (original_chain_inside_mono Set.inter_subset_right hw)
  obtain ⟨p,_,dp⟩:=an_actual_supported_cycle_fills_inside_its_own_subspace_if_the_same_intrinsic_degree_homology_is_zero U n H₁ P hP Pc
  obtain ⟨q,_,dq⟩:=an_actual_supported_cycle_fills_inside_its_own_subspace_if_the_same_intrinsic_degree_homology_is_zero V n H₂ Q hQ Qc
  refine ⟨p+q+H,?_⟩
  rw [map_add,map_add,dp,dq,HB]
  change (u+w+(v+w))+(z+Z)=z
  calc
    _=(w+w)+((u+v)+(z+Z)) := by ac_rfl
    _=_ := by
      rw [actualHigherOpenPairSumTwice,zero_add,join]
      calc
        Z+(z+Z)=(Z+Z)+z := by ac_rfl
        _=z := by rw [actualHigherOpenPairSumTwice,zero_add]

theorem the_same_two_open_rooms_with_vanishing_and_their_actual_intersection_fill_all_higher_original_absolute_cycles
    (U V : Set X) (uo : IsOpen U) (vo : IsOpen V) (cover : U∪V=univ) (n : ℕ)
    (H₁ : OriginalAllCyclesFillInActualDegree U (n+1))
    (H₂ : OriginalAllCyclesFillInActualDegree V (n+1))
    (H₁₂ : OriginalAllCyclesFillInActualDegree (Set.Elem (U∩V)) n) :
    OriginalAllCyclesFillInActualDegree X (n+1) := by
  apply actual_two_open_rooms_can_pay_any_one_absolute_cycle_if_the_same_intersection_pays_its_boundary
    U V uo vo cover (n+1) H₁ H₂
  intro c hc h
  obtain ⟨z,dz⟩:=h
  apply an_actual_supported_cycle_fills_inside_its_own_subspace_if_the_same_intrinsic_degree_homology_is_zero
    (U∩V) n H₁₂ c hc
  rw [←dz,original_standard_degree_two_successive_boundaries_are_zero]

theorem two_actual_disjoint_open_subspaces_with_absent_positive_cycles_also_have_absent_positive_cycles_on_their_own_union
    (U V : Set X) (uo : IsOpen U) (vo : IsOpen V) (cover : U∪V=univ) (sep : Disjoint U V) (n : ℕ)
    (H₁ : OriginalAllCyclesFillInActualDegree U n)
    (H₂ : OriginalAllCyclesFillInActualDegree V n) :
    OriginalAllCyclesFillInActualDegree X n := by
  apply actual_two_open_rooms_can_pay_any_one_absolute_cycle_if_the_same_intersection_pays_its_boundary
    U V uo vo cover n H₁ H₂
  intro c hc _
  rw [Set.disjoint_iff_inter_eq_empty.mp sep] at hc
  refine ⟨0,(originalChainIn (U∩V) (n+1)).zero_mem,?_⟩
  rw [absolute_actual_empty_subspace_has_no_nonzero_singular_chain c hc,map_zero]

#print axioms the_same_two_open_rooms_with_vanishing_and_their_actual_intersection_fill_all_higher_original_absolute_cycles
#print axioms two_actual_disjoint_open_subspaces_with_absent_positive_cycles_also_have_absent_positive_cycles_on_their_own_union
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
