import C30RSeatSpin.OriginalPhysicalSingularSmallChainsCarryExactlyTheOriginalSecondHomology

/-! The subcomplex of genuine ordinary chains in a true subspace is
described by its actual simplex images. A small chain for a cover by
two open rooms is a sum of chains in those two rooms; intersections and
both geometric homotopies preserve the real support, not a label. -/

namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X]

abbrev originalChainIn (B : Set X) (n : ℕ) : Submodule (ZMod 2) (NativeChain X n) :=
  (nativeSubspacePush B n).range

def originalSubspaceSimplex {B : Set X} {n : ℕ} (s : C(NativeSimplex n,X)) (hs : range s⊆B) :
    C(NativeSimplex n,B) :=
  ⟨fun t=>⟨s t,hs ⟨t,rfl⟩⟩,s.continuous.subtype_mk _⟩

private theorem nativeSubspaceSimplex_injective (B : Set X) (n : ℕ) :
    Injective (fun s : C(NativeSimplex n,B)=>
      (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)).comp s) := by
  intro s t h
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun f : C(NativeSimplex n,X)=>f x) h

theorem originalGenerator_lies_in_the_original_subspace {B : Set X} {n : ℕ}
    (s : C(NativeSimplex n,X)) (hs : range s⊆B) :
    nativeGenerator s∈originalChainIn B n := by
  let t := originalSubspaceSimplex s hs
  refine ⟨nativeGenerator t,?_⟩
  change nativeChainPush (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) n (nativeGenerator t)=_
  rw [nativeChainPush_on_generator]
  rfl

theorem original_support_in_actual_subspace_iff {B : Set X} {n : ℕ}
    (z : NativeChain X n) :
    z∈originalChainIn B n ↔ ∀s∈z.support,range s⊆B := by
  classical
  constructor
  · rintro ⟨x,rfl⟩
    intro s h
    change s∈(Finsupp.mapDomain
      (fun t : C(NativeSimplex n,B)=>(⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)).comp t) x).support at h
    rw [Finsupp.mapDomain_support_of_injective (nativeSubspaceSimplex_injective B n)] at h
    obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp h
    rintro _ ⟨y,rfl⟩
    exact (t y).property
  · intro h
    have hs : z=(∑s∈z.support,Finsupp.single s (z s)):= (Finsupp.sum_single z).symm
    rw [hs]
    apply (originalChainIn B n).sum_mem
    intro s hmem
    have e : Finsupp.single s (z s)=z s • nativeGenerator s := by
      simp [nativeGenerator,Finsupp.smul_single]
    rw [e]
    exact (originalChainIn B n).smul_mem _ (originalGenerator_lies_in_the_original_subspace s (h s hmem))

theorem original_chain_inside_mono {B D : Set X} (inc : B⊆D) {n : ℕ}
    {z : NativeChain X n} (h : z∈originalChainIn B n) :
    z∈originalChainIn D n :=
  (original_support_in_actual_subspace_iff z).2
    (fun s hs=>((original_support_in_actual_subspace_iff z).1 h s hs).trans inc)

theorem original_chain_inside_both {B D : Set X} {n : ℕ}
    {z : NativeChain X n} (h : z∈originalChainIn B n) (k : z∈originalChainIn D n) :
    z∈originalChainIn (B∩D) n :=
  (original_support_in_actual_subspace_iff z).2 (fun s hs t ht=>
    ⟨(original_support_in_actual_subspace_iff z).1 h s hs ht,
      (original_support_in_actual_subspace_iff z).1 k s hs ht⟩)

theorem original_subspace_membership_descends_into_the_same_true_open_subspace
    (U B : Set X) {n : ℕ} (z : NativeChain U n)
    (h : nativeSubspacePush U n z∈originalChainIn B n) :
    z∈originalChainIn (Subtype.val ⁻¹' B) n := by
  classical
  refine (original_support_in_actual_subspace_iff z).2 (fun s hs t ht=>?_)
  have m : (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X)).comp s∈
      (nativeSubspacePush U n z).support := by
    change (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X)).comp s∈
      (Finsupp.mapDomain (fun t : C(NativeSimplex n,U)=>
        (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X)).comp t) z).support
    rw [Finsupp.mapDomain_support_of_injective (nativeSubspaceSimplex_injective U n)]
    exact Finset.mem_image.mpr ⟨s,hs,rfl⟩
  obtain ⟨w,rfl⟩:=ht
  exact (original_support_in_actual_subspace_iff _).1 h _ m ⟨w,rfl⟩

theorem original_subspace_membership_ascends_into_the_same_ambient_space
    (U B : Set X) {n : ℕ} (z : NativeChain U n)
    (h : z∈originalChainIn (Subtype.val ⁻¹' B) n) :
    nativeSubspacePush U n z∈originalChainIn B n := by
  classical
  apply (original_support_in_actual_subspace_iff _).2
  intro s hs
  change s∈(Finsupp.mapDomain (fun t : C(NativeSimplex n,U)=>
    (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X)).comp t) z).support at hs
  rw [Finsupp.mapDomain_support_of_injective (nativeSubspaceSimplex_injective U n)] at hs
  obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hs
  rintro _ ⟨w,rfl⟩
  exact (original_support_in_actual_subspace_iff z).1 h t ht ⟨w,rfl⟩

theorem original_singular_chain_inside_is_small_on_its_own_single_subspace
    {B : Set X} {n : ℕ} (z : NativeChain X n) :
    z∈originalChainIn B n ↔ z∈originalSmallSingularChains (fun _ : Unit=>B) n := by
  constructor
  · rintro ⟨k,rfl⟩
    classical
    induction k using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact (originalSmallSingularChains _ _).zero_mem
    | add s t ps pt =>
      rw [map_add]
      exact (originalSmallSingularChains _ _).add_mem ps pt
    | single s c =>
      have e : Finsupp.single s c=c • nativeGenerator s := by simp [nativeGenerator,Finsupp.smul_single]
      rw [e,map_smul]
      change c • nativeChainPush (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) n (nativeGenerator s)∈_
      rw [nativeChainPush_on_generator]
      refine (originalSmallSingularChains _ _).smul_mem c (Submodule.subset_span ⟨_,⟨(),?_⟩,rfl⟩)
      rintro _ ⟨y,rfl⟩
      exact (s y).property
  · have h : originalSmallSingularChains (fun _ : Unit=>B) n≤originalChainIn B n := by
      apply Submodule.span_le.mpr
      rintro _ ⟨s,⟨_,hr⟩,rfl⟩
      exact originalGenerator_lies_in_the_original_subspace s hr
    exact fun t=>h t

theorem original_singular_subdivision_keeps_any_actual_subspace
    {B : Set X} {n : ℕ} (k : ℕ) (z : NativeChain X n) (h : z∈originalChainIn B n) :
    originalGenuineSubdivisionIterate X n k z∈originalChainIn B n :=
  (original_singular_chain_inside_is_small_on_its_own_single_subspace _).2
    (all_original_iterated_subdivisions_preserve_the_actual_small_chain_submodule
      (fun _ : Unit=>B) n k z ((original_singular_chain_inside_is_small_on_its_own_single_subspace z).1 h))

theorem original_singular_subdivision_homotopy_keeps_any_actual_subspace
    {B : Set X} {n : ℕ} (k : ℕ) (z : NativeChain X n) (h : z∈originalChainIn B n) :
    originalNativeIteratedSubdivisionHomotopy X n k z∈originalChainIn B (n+1) :=
  (original_singular_chain_inside_is_small_on_its_own_single_subspace _).2
    (all_original_iterated_parameter_homotopies_preserve_the_true_small_chain_submodule
      (fun _ : Unit=>B) n k z ((original_singular_chain_inside_is_small_on_its_own_single_subspace z).1 h))

theorem original_two_boundary_keeps_any_actual_subspace
    {B : Set X} {z : NativeChain X 2} (h : z∈originalChainIn B 2) :
    nativeDel2 X z∈originalChainIn B 1 := by
  obtain ⟨w,rfl⟩:=h
  exact ⟨nativeDel2 B w,(nativeDel2_push (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) w).symm⟩

theorem original_three_boundary_keeps_any_actual_subspace
    {B : Set X} {z : NativeChain X 3} (h : z∈originalChainIn B 3) :
    nativeDel3 X z∈originalChainIn B 2 := by
  obtain ⟨w,rfl⟩:=h
  exact ⟨nativeDel3 B w,(nativeDel3_push (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) w).symm⟩

def originalTwoPhysicalRooms (U V : Set X) (i : Bool) : Set X := if i then V else U

theorem original_small_singular_chain_in_two_rooms_splits_as_two_actual_subspace_chains
    (U V : Set X) {n : ℕ} (z : NativeChain X n)
    (h : z∈originalSmallSingularChains (originalTwoPhysicalRooms U V) n) :
    ∃u∈originalChainIn U n,∃v∈originalChainIn V n,u+v=z := by
  apply Submodule.mem_sup.mp
  refine (show originalSmallSingularChains (originalTwoPhysicalRooms U V) n≤
        originalChainIn U n⊔originalChainIn V n from ?_) h
  apply Submodule.span_le.mpr
  rintro _ ⟨s,⟨i,hs⟩,rfl⟩
  cases i with
  | false => exact Submodule.mem_sup.mpr ⟨nativeGenerator s,
      originalGenerator_lies_in_the_original_subspace s (show range s⊆U from hs),
      0,(originalChainIn V n).zero_mem,add_zero _⟩
  | true => exact Submodule.mem_sup.mpr ⟨0,(originalChainIn U n).zero_mem,nativeGenerator s,
      originalGenerator_lies_in_the_original_subspace s (show range s⊆V from hs),zero_add _⟩

#print axioms original_support_in_actual_subspace_iff
#print axioms original_subspace_membership_descends_into_the_same_true_open_subspace
#print axioms original_singular_subdivision_homotopy_keeps_any_actual_subspace
#print axioms original_small_singular_chain_in_two_rooms_splits_as_two_actual_subspace_chains
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
