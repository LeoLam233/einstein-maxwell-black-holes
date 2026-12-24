import C30RSeatSpin.OriginalPhysicalSingularBoundariesAndContractionsInEveryActualPositiveDegree

/-! Absolute contractibility and homotopy invariance on the very same
genuine singular chains.  This all-degree contracting argument reads
the adjacent numbers of true constant faces modulo two. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def OriginalAllCyclesFillInActualDegree (X : Type u) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ z : NativeChain X (n+1),originalStandardDegreeBoundary X n z=0 →
    ∃ w : NativeChain X (n+2),originalStandardDegreeBoundary X (n+1) w=z

theorem the_actual_original_contraction_fills_every_genuine_positive_degree_singular_cycle
    (b : X) (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X b)) (n : ℕ) :
    OriginalAllCyclesFillInActualDegree X n := by
  intro z hz
  let c (j : ℕ) := ContinuousMap.const (NativeSimplex j) b
  have df (j : ℕ) : originalStandardDegreeBoundary X j (nativeGenerator (c (j+1)))=
      ((j+2:ℕ):ZMod 2) • nativeGenerator (c j) := by
    rw [original_standard_degree_boundary_reads_the_genuine_sum_of_faces]
    simp only [c,ContinuousMap.const_comp,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
  let g : C(X,X) := ContinuousMap.const X b
  obtain ⟨r,hr⟩:=(pinnedOriginalContractionProof% a_constant_push_of_any_original_singular_chain_is_a_multiple_of_its_same_constant_generator) b (n+1) z
  change nativeChainPush g (n+1) z=r • nativeGenerator (c (n+1)) at hr
  have zero : r*((n+2:ℕ):ZMod 2)=0 := by
    have h := original_standard_degree_boundary_pushes_each_same_real_face g n z
    rw [hz,map_zero,hr,map_smul,df,smul_smul] at h
    have eq := congrArg (fun v : NativeChain X n=>v (c n)) h
    simpa only [Finsupp.smul_apply,nativeGenerator,Finsupp.single_eq_same,smul_eq_mul,mul_one,Finsupp.zero_apply] using eq
  have scalar : r*((n+1+2:ℕ):ZMod 2)=r := by
    rw [show n+1+2=n+2+1 by omega,Nat.cast_add,Nat.cast_one,mul_add,zero,mul_one,zero_add]
  obtain ⟨w,hw⟩:=the_actual_original_singular_homotopy_is_read_on_every_genuine_positive_degree_cycle H n z hz
  change nativeChainPush (ContinuousMap.id X) (n+1) z=
    originalStandardDegreeBoundary X (n+1) w+nativeChainPush g (n+1) z at hw
  rw [(pinnedOriginalContractionProof% actual_original_native_id_acts_on_the_same_chain),hr] at hw
  refine ⟨w+r • nativeGenerator (c (n+2)),?_⟩
  rw [map_add,map_smul,df,smul_smul,scalar]
  exact hw.symm

theorem a_genuine_homotopy_equivalence_preserves_vanishing_of_the_same_actual_positive_degree_singular_homology
    (E : ContinuousMap.HomotopyEquiv X Y) (n : ℕ)
    (H : OriginalAllCyclesFillInActualDegree X n) :
    OriginalAllCyclesFillInActualDegree Y n := by
  intro z hz
  let v := nativeChainPush E.invFun (n+1) z
  have dv : originalStandardDegreeBoundary X n v=0 := by
    dsimp only [v]
    rw [original_standard_degree_boundary_pushes_each_same_real_face,hz,map_zero]
  obtain ⟨w,hw⟩:=H v dv
  obtain ⟨T⟩:=E.right_inv
  obtain ⟨u,hu⟩:=the_actual_original_singular_homotopy_is_read_on_every_genuine_positive_degree_cycle T n z hz
  rw [actual_native_singular_chain_push_preserves_the_identical_continuous_composition,
    LinearMap.comp_apply,(pinnedOriginalContractionProof% actual_original_native_id_acts_on_the_same_chain)] at hu
  change nativeChainPush E.toFun (n+1) v=originalStandardDegreeBoundary Y (n+1) u+z at hu
  rw [←hw,←original_standard_degree_boundary_pushes_each_same_real_face] at hu
  let D := originalStandardDegreeBoundary Y (n+1) u
  have self : D+D=0 := by ext p; exact (show ∀ c : ZMod 2,c+c=0 by decide) _
  refine ⟨u+nativeChainPush E.toFun (n+2) w,?_⟩
  rw [map_add,hu]
  change D+(D+z)=z
  rw [←add_assoc,self,zero_add]

#print axioms the_actual_original_contraction_fills_every_genuine_positive_degree_singular_cycle
#print axioms a_genuine_homotopy_equivalence_preserves_vanishing_of_the_same_actual_positive_degree_singular_homology
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
