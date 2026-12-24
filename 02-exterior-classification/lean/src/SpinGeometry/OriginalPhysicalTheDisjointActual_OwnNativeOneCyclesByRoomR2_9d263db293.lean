import C30RSeatSpin.OriginalPhysicalTheTwoActualOpenHalvesAndTheirOwnCollarOneCycleFillingsPayTheWholeDoubleSpinCoboundary

/-! The overlap of the actual enlarged open halves of a finite-face
double is not required to be connected. Its signed collars are disjoint
open components. One absolute singular segment stays in precisely one
such physical room; hence the componentwise true mod-two fillings
suffice for the obstruction gluing of the very same double. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity
open scoped Topology
noncomputable section
set_option autoImplicit false

universe u v
variable {X : Type u} [TopologicalSpace X] {I : Type v}

theorem all_one_cycles_of_the_actual_disjoint_open_collar_union_are_filled_by_its_own_room_fillings
    (U : I→Set X) (uo : ∀i,IsOpen (U i)) (sep : Pairwise fun i j=>Disjoint (U i) (U j))
    (cover : ∀x,∃i,x∈U i)
    (fill : ∀ (i : I) (z : NativeChain (U i) 1),nativeDel1 (U i) z=0→
      ∃ c : NativeChain (U i) 2,nativeDel2 (U i) c=z)
    (z : NativeChain X 1) (closed : nativeDel1 X z=0) :
    ∃ c : NativeChain X 2,nativeDel2 X c=z := by
  classical
  let room (x : X) : I := (cover x).choose
  have own (x : X) : x∈U (room x) := (cover x).choose_spec
  have unique (x : X) (i : I) (hx : x∈U i) : room x=i := by
    by_contra ne
    exact Set.disjoint_left.mp (sep ne) (own x) hx
  have cl (i : I) : IsClopen (U i) := by
    have eq : (U i)ᶜ=⋃ j : {j : I // j≠i},U j.val := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj⟩ := cover x
        have ji : j≠i := fun e=>hx (e ▸ hj)
        exact mem_iUnion.mpr ⟨⟨j,ji⟩,hj⟩
      · intro hx hi
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact Set.disjoint_left.mp (sep j.property) hj hi
    have op : IsOpen (U i)ᶜ := eq.symm ▸ isOpen_iUnion (fun j=>uo j.val)
    exact ⟨by simpa only [compl_compl] using op.isClosed_compl,uo i⟩
  by_contra nofill
  let W := (nativeDel2 X).range
  have nz : W.mkQ z≠0 := by
    intro h
    have hz : z∈LinearMap.ker W.mkQ := h
    rw [Submodule.ker_mkQ] at hz
    exact nofill (LinearMap.mem_range.mp hz)
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨φ,φnz⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) nz
  let L : NativeChain X 1→ₗ[ZMod 2]ZMod 2 := φ.comp W.mkQ
  have zeroBoundary (q : NativeChain X 2) : L (nativeDel2 X q)=0 := by
    have m : nativeDel2 X q∈W := ⟨q,rfl⟩
    have m' : nativeDel2 X q∈LinearMap.ker W.mkQ := by simpa only [Submodule.ker_mkQ]
    exact (congrArg φ m').trans (map_zero φ)
  have roomFill (i : I) :
      ∃ β : NativeVertices (U i)→ₗ[ZMod 2]ZMod 2,
        β.comp (nativeDel1 (U i))=L.comp (nativeSubspacePush (U i) 1) := by
    apply linear_functional_coboundary_of_kills_cycles
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    obtain ⟨c,ce⟩ := fill i w hw
    change L (nativeSubspacePush (U i) 1 w)=0
    rw [←ce]
    have natural := nativeDel2_push (⟨Subtype.val,continuous_subtype_val⟩ : C(U i,X)) c
    exact (congrArg L natural.symm).trans (zeroBoundary (nativeSubspacePush (U i) 2 c))
  choose β hβ using roomFill
  let b (x : X) : ZMod 2 := β (room x) (Finsupp.single ⟨x,own x⟩ 1)
  have readb (x : X) (i : I) (hx : x∈U i) : b x=β i (Finsupp.single ⟨x,hx⟩ 1) := by
    have eq := unique x i hx
    subst i
    rfl
  let B : NativeVertices X→ₗ[ZMod 2]ZMod 2 :=
    Finsupp.lsum (ZMod 2) (fun x=>LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) (b x))
  have point (x : X) : B (Finsupp.single x 1)=b x := by
    change (Finsupp.lsum (ZMod 2)
      (fun x=>LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) (b x))) (Finsupp.single x 1)=_
    rw [Finsupp.lsum_single,LinearMap.toSpanSingleton_apply_one]
  have onGenerator (p : C(NativeSimplex 1,X)) :
      L (nativeGenerator p)=B (nativeDel1 X (nativeGenerator p)) := by
    let a : NativeSimplex 1 := StdSimplex.single 0
    let j := room (p a)
    have pCl : IsClopen (p ⁻¹' (U j)) :=
      ⟨(cl j).1.preimage p.continuous,(cl j).2.preimage p.continuous⟩
    have pa : a∈p ⁻¹' (U j) := own (p a)
    have allP (y : NativeSimplex 1) : p y∈U j := by
      rcases isClopen_iff.mp pCl with empty|whole
      · rw [empty] at pa
        exact False.elim pa
      · have h : y∈p ⁻¹' (U j) := whole.symm ▸ mem_univ _
        exact h
    let g : C(NativeSimplex 1,U j) := ⟨fun y=>⟨p y,allP y⟩,p.continuous.subtype_mk _⟩
    let inc : C(U j,X) := ⟨Subtype.val,continuous_subtype_val⟩
    have same : inc.comp g=p := by
      ext y
      rfl
    have pg : nativeSubspacePush (U j) 1 (nativeGenerator g)=nativeGenerator p := by
      change nativeChainPush inc 1 (nativeGenerator g)=nativeGenerator p
      rw [nativeChainPush_on_generator,same]
    have ev := LinearMap.congr_fun (hβ j) (nativeGenerator g)
    change β j (nativeDel1 (U j) (nativeGenerator g))=L (nativeSubspacePush (U j) 1 (nativeGenerator g)) at ev
    rw [pg,nativeDel1_on_pointed_simplex,map_sub] at ev
    rw [nativeDel1_on_pointed_simplex,map_sub,point,point,readb _ j (allP _),readb _ j (allP _)]
    exact ev.symm
  have eq : L=B.comp (nativeDel1 X) := by
    apply Finsupp.lhom_ext
    intro p a
    have ea : Finsupp.single p a=a • nativeGenerator p := by simp [nativeGenerator,Finsupp.smul_single]
    rw [ea,map_smul,map_smul]
    exact congrArg (fun t : ZMod 2=>a • t) (onGenerator p)
  apply φnz
  change L z=0
  rw [eq,LinearMap.comp_apply,closed,map_zero]

theorem the_actual_overlap_of_the_two_original_double_rooms_needs_only_the_true_componentwise_collar_one_cycle_fillings
    (B : Set X) (U : I→Set B) (uo : ∀i,IsOpen (U i))
    (sep : Pairwise fun i j=>Disjoint (U i) (U j)) (cover : ∀x,∃ i,x∈U i)
    (fill : ∀ (i : I) (z : NativeChain (U i) 1),nativeDel1 (U i) z=0→
      ∃ c : NativeChain (U i) 2,nativeDel2 (U i) c=z)
    (z : NativeChain X 1) (inside : z∈originalChainIn B 1) (closed : nativeDel1 X z=0) :
    ∃ c∈originalChainIn B 2,nativeDel2 X c=z := by
  obtain ⟨v,hv⟩ := inside
  let inc : C(B,X) := ⟨Subtype.val,continuous_subtype_val⟩
  have vc : nativeDel1 B v=0 := by
    apply original_actual_vertex_push_is_injective_when_same_point_map_is_injective inc Subtype.val_injective
    rw [map_zero,←original_true_one_boundary_pays_its_same_actual_two_endpoint_push]
    change nativeDel1 X (nativeSubspacePush B 1 v)=0
    rw [hv,closed]
  obtain ⟨c,cv⟩ :=
    all_one_cycles_of_the_actual_disjoint_open_collar_union_are_filled_by_its_own_room_fillings U uo sep cover fill v vc
  refine ⟨nativeSubspacePush B 2 c,⟨c,rfl⟩,?_⟩
  change nativeDel2 X (nativeChainPush inc 2 c)=z
  rw [nativeDel2_push,cv]
  exact hv

#print axioms all_one_cycles_of_the_actual_disjoint_open_collar_union_are_filled_by_its_own_room_fillings
#print axioms the_actual_overlap_of_the_two_original_double_rooms_needs_only_the_true_componentwise_collar_one_cycle_fillings
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
