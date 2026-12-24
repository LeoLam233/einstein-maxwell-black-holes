import C30RSeatSpin.OriginalPhysicalLocalRelativeSecondHomologyVanishesInTheContractibleRoom

/-! Exact chain-level overlap glue in the real singular pair. Whenever
two actual subspace chains cancel modulo the original relative set,
their common residue is supported in the actual intersection. This
is the relative Mayer–Vietoris kernel assertion on genuine chain
representatives; neither an abstract nerve nor an extra boundary copy
is used. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity
open scoped BigOperators Topology
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X]

private theorem original_relative_cut_coefficient_same_if_sum_zero
    {a b : ZMod 2} (h : a+b=0) : a=b :=
  add_right_cancel (h.trans ((show ∀z : ZMod 2,z+z=0 by decide) b).symm)

theorem two_genuine_subspace_chains_that_cancel_modulo_the_original_relative_set_have_a_single_real_intersection_residue
    (U V B : Set X) {n : ℕ} (u v : NativeChain X n)
    (hu : u∈originalChainIn U n) (hv : v∈originalChainIn V n)
    (cancel : u+v∈originalChainIn B n) :
    ∃ w∈originalChainIn (U∩V) n,
      u+w∈originalChainIn (U∩B) n ∧ v+w∈originalChainIn (V∩B) n := by
  classical
  let w : NativeChain X n := u.filter (fun s=>¬range s⊆B)
  have same (s : C(NativeSimplex n,X)) (h : ¬range s⊆B) : u s=v s := by
    have nz : s∉(u+v).support :=
      fun ne=>h ((original_support_in_actual_subspace_iff _).1 cancel s ne)
    have eq : (u+v) s=0 := by
      by_contra h
      exact nz (Finsupp.mem_support_iff.mpr h)
    change u s+v s=0 at eq
    exact original_relative_cut_coefficient_same_if_sum_zero eq
  have wkeep (s : C(NativeSimplex n,X)) (h : ¬range s⊆B) : w s=u s := by
    simp [w,Finsupp.filter_apply,h]
  have wkill (s : C(NativeSimplex n,X)) (h : range s⊆B) : w s=0 := by
    simp [w,Finsupp.filter_apply,h]
  have wU : w∈originalChainIn U n := by
    apply (original_support_in_actual_subspace_iff _).2
    intro s hs
    have ne : w s≠0 := Finsupp.mem_support_iff.mp hs
    have notB : ¬range s⊆B := fun t=>ne (wkill s t)
    rw [wkeep s notB] at ne
    exact (original_support_in_actual_subspace_iff _).1 hu s (Finsupp.mem_support_iff.mpr ne)
  have wV : w∈originalChainIn V n := by
    apply (original_support_in_actual_subspace_iff _).2
    intro s hs
    have ne : w s≠0 := Finsupp.mem_support_iff.mp hs
    have notB : ¬range s⊆B := fun t=>ne (wkill s t)
    rw [wkeep s notB,same s notB] at ne
    exact (original_support_in_actual_subspace_iff _).1 hv s (Finsupp.mem_support_iff.mpr ne)
  have bodyU : u+w∈originalChainIn B n := by
    apply (original_support_in_actual_subspace_iff _).2
    intro s hs
    by_contra hn
    have ne : (u+w) s≠0 := Finsupp.mem_support_iff.mp hs
    change u s+w s≠0 at ne
    apply ne
    rw [wkeep s hn]
    exact (show ∀a : ZMod 2,a+a=0 by decide) (u s)
  have bodyV : v+w∈originalChainIn B n := by
    apply (original_support_in_actual_subspace_iff _).2
    intro s hs
    by_contra hn
    have ne : (v+w) s≠0 := Finsupp.mem_support_iff.mp hs
    change v s+w s≠0 at ne
    have f : w s=v s := (wkeep s hn).trans (same s hn)
    apply ne
    rw [f]
    exact (show ∀a : ZMod 2,a+a=0 by decide) (v s)
  exact ⟨w,original_chain_inside_both wU wV,
    original_chain_inside_both ((originalChainIn U n).add_mem hu wU) bodyU,
    original_chain_inside_both ((originalChainIn V n).add_mem hv wV) bodyV⟩

theorem the_actual_relative_boundary_of_a_two_room_relative_cycle_is_one_real_intersection_one_cycle_modulo_the_same_relative_set
    (U V B : Set X) (u v : NativeChain X 2)
    (hu : u∈originalChainIn U 2) (hv : v∈originalChainIn V 2)
    (closed : originalRelativeTwoCycle B (u+v)) :
    ∃ w∈originalChainIn (U∩V) 1,
      nativeDel1 X w∈(originalNativeVertexPush
        (⟨Subtype.val,continuous_subtype_val⟩ : C(Set.Elem ((U∩V)∩B),X))).range ∧
      nativeDel2 X u+w∈originalChainIn (U∩B) 1 ∧
      nativeDel2 X v+w∈originalChainIn (V∩B) 1 := by
  have eq : nativeDel2 X u+nativeDel2 X v∈originalChainIn B 1 := by
    rw [←map_add]
    exact closed
  obtain ⟨w,hw,plusU,plusV⟩:=
    two_genuine_subspace_chains_that_cancel_modulo_the_original_relative_set_have_a_single_real_intersection_residue
      U V B _ _ (original_two_boundary_keeps_any_actual_subspace hu)
      (original_two_boundary_keeps_any_actual_subspace hv) eq
  obtain ⟨v₀,hv₀⟩:=plusU
  obtain ⟨u₀,hu₀⟩:=plusV
  let U' := U∩B
  let V' := V∩B
  -- A 0-chain in either actual subspace is read from both true inclusions.
  have A' : nativeDel1 X w=(originalNativeVertexPush
      (⟨Subtype.val,continuous_subtype_val⟩ : C(U',X))) (nativeDel1 U' v₀) := by
    rw [←original_true_one_boundary_pays_its_same_actual_two_endpoint_push]
    rw [show nativeChainPush (⟨Subtype.val,continuous_subtype_val⟩ : C(U',X)) 1 v₀=
      nativeDel2 X u+w from hv₀,map_add,nativeDel1_del2,zero_add]
  have B' : nativeDel1 X w=(originalNativeVertexPush
      (⟨Subtype.val,continuous_subtype_val⟩ : C(V',X))) (nativeDel1 V' u₀) := by
    rw [←original_true_one_boundary_pays_its_same_actual_two_endpoint_push]
    rw [show nativeChainPush (⟨Subtype.val,continuous_subtype_val⟩ : C(V',X)) 1 u₀=
      nativeDel2 X v+w from hu₀,map_add,nativeDel1_del2,zero_add]
  refine ⟨w,hw,?_,⟨v₀,hv₀⟩,⟨u₀,hu₀⟩⟩
  -- The two actual vertex supports meet in ((U∩V)∩B).
  classical
  have supportU (x : X) (h : x∈(nativeDel1 X w).support) : x∈U' := by
    rw [A'] at h
    change x∈(Finsupp.mapDomain (Subtype.val : U'→X) (nativeDel1 U' v₀)).support at h
    rw [Finsupp.mapDomain_support_of_injective (Subtype.val_injective : Injective (Subtype.val : U'→X))] at h
    obtain ⟨y,_,rfl⟩:=Finset.mem_image.mp h
    exact y.property
  have supportV (x : X) (h : x∈(nativeDel1 X w).support) : x∈V' := by
    rw [B'] at h
    change x∈(Finsupp.mapDomain (Subtype.val : V'→X) (nativeDel1 V' u₀)).support at h
    rw [Finsupp.mapDomain_support_of_injective (Subtype.val_injective : Injective (Subtype.val : V'→X))] at h
    obtain ⟨y,_,rfl⟩:=Finset.mem_image.mp h
    exact y.property
  let R := (U∩V)∩B
  let W := nativeDel1 X w
  let inc : C(R,X) := ⟨Subtype.val,continuous_subtype_val⟩
  have R' : ∀x∈W.support,x∈R := fun x hx=>⟨⟨(supportU x hx).1,(supportV x hx).1⟩,(supportU x hx).2⟩
  let lin := originalNativeVertexPush inc
  have exactWrite : W=∑x∈W.support,Finsupp.single x (W x) := (Finsupp.sum_single W).symm
  change W∈lin.range
  rw [exactWrite]
  apply lin.range.sum_mem
  intro x hx
  refine ⟨Finsupp.single ⟨x,R' x hx⟩ (W x),?_⟩
  change Finsupp.mapDomain (Subtype.val : R→X) (Finsupp.single ⟨x,R' x hx⟩ (W x))=_
  rw [Finsupp.mapDomain_single]

#print axioms two_genuine_subspace_chains_that_cancel_modulo_the_original_relative_set_have_a_single_real_intersection_residue
#print axioms the_actual_relative_boundary_of_a_two_room_relative_cycle_is_one_real_intersection_one_cycle_modulo_the_same_relative_set
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
