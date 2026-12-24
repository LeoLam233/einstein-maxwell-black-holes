import C30RSeatSpin.OriginalTruncatedCoreModTwoOrdinaryPairChain
import integration_tod3.SpinActualObstructionCoboundaryPoly

/-! At the original C30R truncation, a genuine singular simplex in the
boundary stays on exactly one of its old angular spheres. Decomposing
chains by this same label commutes with the actual faces; hence the
ordinary pair argument uses exactly the individual spheres on which
the physical frame is available. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Convexity Function
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {X A I : Type*} [TopologicalSpace X] [TopologicalSpace A] [T2Space X] [CompactSpace A]

variable (C : I→ActualTopologicalProductCollar X A) (b : I→ℝ) (hb : ∀ i,(C i).lower<b i)
variable (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) (J : Finset I)

local notation "K" => (Set.Elem (actualCollarTruncationCore C b J))
local notation "B" => (Set.Elem (nativeActualCoreBoundary C b J))

private def boundaryPatch (i : J) : Set B := fun x=>x.val.val∈(C i.val).U

private theorem boundaryPatch_open (i : J) : IsOpen (boundaryPatch C b J i) :=
  (C i.val).U.isOpen.preimage (continuous_subtype_val.comp continuous_subtype_val)

include sep in
private theorem boundaryPatch_disjoint {i j : J} (h : i≠j) :
    Disjoint (boundaryPatch C b J i) (boundaryPatch C b J j) :=
  Set.disjoint_left.mpr (fun x hi hj=>
    Set.disjoint_left.mp (sep (fun e=>h (Subtype.ext e))) hi hj)

include hb sep in
private theorem boundaryPatch_cover (x : B) : ∃ i : J,x∈boundaryPatch C b J i := by
  obtain ⟨i,hi,a,e⟩ :=
    (native_core_boundary_membership_is_an_original_cut_sphere C b hb sep J x.val).mp x.property
  exact ⟨⟨i,hi⟩, by change x.val.val∈(C i).U; rw [←e]; exact ((C i).coordinates.symm _).property⟩

include hb sep in
private theorem boundaryPatch_height (i : J) (x : B) (hx : x∈boundaryPatch C b J i) :
    ((C i.val).coordinates ⟨x.val.val,hx⟩).2.1=b i.val := by
  obtain ⟨j,hj,a,e⟩ :=
    (native_core_boundary_membership_is_an_original_cut_sphere C b hb sep J x.val).mp x.property
  have z : x∈boundaryPatch C b J ⟨j,hj⟩ := by
    change x.val.val∈(C j).U
    rw [←e]
    exact ((C j).coordinates.symm _).property
  have ee : (⟨j,hj⟩ : J)=i := by
    by_contra ne
    exact Set.disjoint_left.mp (boundaryPatch_disjoint C b sep J ne) z hx
  have vv : j=i.val := congrArg Subtype.val ee
  subst j
  have y : (⟨x.val.val,hx⟩ : (C i.val).U)=
      (C i.val).coordinates.symm (a,⟨b i.val,hb i.val⟩) := Subtype.ext e.symm
  rw [y,(C i.val).coordinates.apply_symm_apply]

/-- The actual angular sphere, embedded through the original cut label
and the same product collar that defined the truncation. -/
def nativeCoreSphereInclusion (i : J) : C(A,B) := by
  let e : A→X := fun a=>((C i.val).coordinates.symm (a,⟨b i.val,hb i.val⟩)).val
  have ec : Continuous e := continuous_subtype_val.comp
    ((C i.val).coordinates.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have k (a : A) : e a∈actualCollarTruncationCore C b J := by
    let u := (C i.val).coordinates.symm (a,⟨b i.val,hb i.val⟩)
    exact (actual_spin_inside_one_true_original_collar_the_core_cut_is_exactly_its_own_radial_inequality
      C b sep J i.val i.property u).mpr (by
        change ((C i.val).coordinates ((C i.val).coordinates.symm (a,⟨b i.val,hb i.val⟩))).2.1≤b i.val
        rw [(C i.val).coordinates.apply_symm_apply])
  have rim (a : A) : (⟨e a,k a⟩ : K)∈nativeActualCoreBoundary C b J :=
    (native_core_boundary_membership_is_an_original_cut_sphere C b hb sep J _).mpr
      ⟨i.val,i.property,a,rfl⟩
  exact ⟨fun a=>⟨⟨e a,k a⟩,rim a⟩,(ec.subtype_mk k).subtype_mk rim⟩

include hb sep in
private theorem simplex_uses_its_own_single_patch {n : ℕ} (s : C(NativeSimplex n,B)) :
    ∃! i : J,∀ x,s x∈boundaryPatch C b J i := by
  let x₀ : NativeSimplex n := StdSimplex.single 0
  obtain ⟨i,hi⟩ := boundaryPatch_cover C b hb sep J (s x₀)
  let U := boundaryPatch C b J i
  let V := ⋃ j : {j : J // j≠i},boundaryPatch C b J j.val
  have uOpen : IsOpen U := boundaryPatch_open C b J i
  have vOpen : IsOpen V := isOpen_iUnion (fun j=>boundaryPatch_open C b J j.val)
  have dis : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro x hu hv
    obtain ⟨j,hj⟩ := mem_iUnion.mp hv
    exact Set.disjoint_left.mp (boundaryPatch_disjoint C b sep J (Ne.symm j.property)) hu hj
  have cov : range s⊆U∪V := by
    intro x _
    obtain ⟨j,hj⟩ := boundaryPatch_cover C b hb sep J x
    by_cases H : j=i
    · subst j
      exact Or.inl hj
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,H⟩,hj⟩)
  have pre : IsPreconnected (range s) := isPreconnected_range s.continuous
  have sub := pre.subset_left_of_subset_union uOpen vOpen dis cov ⟨s x₀,mem_range_self x₀,hi⟩
  refine ⟨i,fun x=>sub (mem_range_self x),?_⟩
  intro j hj
  by_contra ne
  exact Set.disjoint_left.mp (boundaryPatch_disjoint C b sep J ne) (hj x₀) hi

private def angularSimplex (i : J) {n : ℕ} (s : C(NativeSimplex n,B))
    (h : ∀ t,s t∈boundaryPatch C b J i) : C(NativeSimplex n,A) :=
  ⟨fun t=>((C i.val).coordinates ⟨(s t).val.val,h t⟩).1,
    (continuous_fst.comp (C i.val).coordinates.continuous).comp
      ((continuous_subtype_val.comp (continuous_subtype_val.comp s.continuous)).subtype_mk h)⟩

private theorem putBack_angularSimplex (i : J) {n : ℕ} (s : C(NativeSimplex n,B))
    (h : ∀ t,s t∈boundaryPatch C b J i) :
    (nativeCoreSphereInclusion C b hb sep J i).comp (angularSimplex C b J i s h)=s := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  let a := (⟨(s x).val.val,h x⟩ : (C i.val).U)
  let u := (C i.val).coordinates a
  have hh : u.2.val=b i.val := boundaryPatch_height C b hb sep J i (s x) (h x)
  change ((C i.val).coordinates.symm (u.1,⟨b i.val,hb i.val⟩)).val = a.val
  rw [show (⟨b i.val,hb i.val⟩ : Ioi (C i.val).lower)=u.2 from Subtype.ext hh.symm]
  rw [Prod.eta,(C i.val).coordinates.symm_apply_apply]

include hb sep in
private theorem triangular_face_uses_the_same_patch
    (i : J) (s : C(NativeSimplex 2,B)) (k : Fin 3) :
    (∀ t,(s.comp (singularTriangleFace k)) t∈boundaryPatch C b J i) ↔
      ∀t,s t∈boundaryPatch C b J i := by
  constructor
  · intro face
    obtain ⟨j,hj,_⟩ := simplex_uses_its_own_single_patch C b hb sep J s
    have eq : j=i := by
      by_contra ne
      have h0 := face (StdSimplex.single 0)
      exact Set.disjoint_left.mp (boundaryPatch_disjoint C b sep J ne)
        (hj (singularTriangleFace k (StdSimplex.single 0))) h0
    rwa [←eq]
  · intro h t
    exact h _

/-- Read only the singular chain on the specified actual boundary sphere,
in the angular variables of that same native collar. -/
def nativeCoreSphereRead (i : J) (n : ℕ) :
    NativeChain B n →ₗ[ZMod 2] NativeChain A n := by
  classical
  exact Finsupp.lsum (ZMod 2) (fun p=>LinearMap.toSpanSingleton (ZMod 2) (NativeChain A n)
    (if h : ∀t,p t∈boundaryPatch C b J i then nativeGenerator (angularSimplex C b J i p h) else 0))

private theorem sphereRead_generator_yes (i : J) {n : ℕ} (p : C(NativeSimplex n,B))
    (h : ∀ t,p t∈boundaryPatch C b J i) :
    nativeCoreSphereRead C b J i n (nativeGenerator p)=nativeGenerator (angularSimplex C b J i p h) := by
  rw [nativeCoreSphereRead,nativeGenerator,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply_one,dif_pos h]

private theorem sphereRead_generator_no (i : J) {n : ℕ} (p : C(NativeSimplex n,B))
    (h : ¬∀ t,p t∈boundaryPatch C b J i) :
    nativeCoreSphereRead C b J i n (nativeGenerator p)=0 := by
  rw [nativeCoreSphereRead,nativeGenerator,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply_one,dif_neg h]

include hb sep in
theorem native_core_sphere_read_commutes_with_the_true_triangle_boundary
    (i : J) (z : NativeChain B 2) :
    nativeDel2 A (nativeCoreSphereRead C b J i 2 z)=nativeCoreSphereRead C b J i 1 (nativeDel2 B z) := by
  classical
  have H : (nativeDel2 A).comp (nativeCoreSphereRead C b J i 2)=
      (nativeCoreSphereRead C b J i 1).comp (nativeDel2 B) := by
    apply Finsupp.lhom_ext
    intro s t
    have gen : Finsupp.single s t=t • nativeGenerator s := by simp [nativeGenerator,Finsupp.smul_single]
    rw [gen,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,nativeDel2_on_pointed_simplex,map_add,map_sub]
    by_cases h : ∀ x,s x∈boundaryPatch C b J i
    · have hf (k : Fin 3) := (triangular_face_uses_the_same_patch C b hb sep J i s k).mpr h
      have row (k : Fin 3) :
          nativeCoreSphereRead C b J i 1 (nativeGenerator (s.comp (singularTriangleFace k)))=
          nativeGenerator ((angularSimplex C b J i s h).comp (singularTriangleFace k)) := by
        rw [sphereRead_generator_yes C b J i _ (hf k)]
        rfl
      rw [sphereRead_generator_yes C b J i s h,nativeDel2_on_pointed_simplex,row,row,row]
    · have hf (k : Fin 3) (e : ∀ x,(s.comp (singularTriangleFace k)) x∈boundaryPatch C b J i) :=
        h ((triangular_face_uses_the_same_patch C b hb sep J i s k).mp e)
      rw [sphereRead_generator_no C b J i s h,map_zero,
        sphereRead_generator_no C b J i _ (hf 2),
        sphereRead_generator_no C b J i _ (hf 0),
        sphereRead_generator_no C b J i _ (hf 1),zero_add,sub_zero]
  exact LinearMap.congr_fun H z

private theorem all_boundary_chains_are_sums_of_their_exact_angular_readings {n : ℕ}
    (z : NativeChain B n) :
    z=∑ i : J,nativeChainPush (nativeCoreSphereInclusion C b hb sep J i) n
      (nativeCoreSphereRead C b J i n z) := by
  classical
  let L : NativeChain B n→ₗ[ZMod 2]NativeChain B n :=
    ∑ i : J,(nativeChainPush (nativeCoreSphereInclusion C b hb sep J i) n).comp
      (nativeCoreSphereRead C b J i n)
  have eq : L=LinearMap.id := by
    apply Finsupp.lhom_ext
    intro p t
    have gen : Finsupp.single p t=t • nativeGenerator p := by simp [nativeGenerator,Finsupp.smul_single]
    rw [gen,map_smul,map_smul]
    congr 1
    obtain ⟨i,hi,huniq⟩ := simplex_uses_its_own_single_patch C b hb sep J p
    change (∑ j : J,(nativeChainPush (nativeCoreSphereInclusion C b hb sep J j) n).comp
      (nativeCoreSphereRead C b J j n)) (nativeGenerator p)=nativeGenerator p
    rw [LinearMap.sum_apply,Finset.sum_eq_single i]
    · rw [LinearMap.comp_apply,sphereRead_generator_yes C b J i p hi,
        nativeChainPush_on_generator,putBack_angularSimplex C b hb sep J i p hi]
    · intro j _ ne
      have zero : ¬∀ t,p t∈boundaryPatch C b J j := fun h=>ne (huniq j h)
      rw [LinearMap.comp_apply,sphereRead_generator_no C b J j p zero,map_zero]
    · intro notin
      exact (notin (Finset.mem_univ i)).elim
  exact (LinearMap.congr_fun eq z).symm.trans (LinearMap.sum_apply _ _ _)

theorem the_real_boundary_two_cycle_is_the_sum_of_true_cycles_in_each_of_its_own_original_cut_spheres
    (z : NativeChain B 2) (hz : nativeDel2 B z=0) :
    ∃ w : J→NativeChain A 2,(∀ i,nativeDel2 A (w i)=0) ∧
      z=∑ i : J,nativeChainPush (nativeCoreSphereInclusion C b hb sep J i) 2 (w i) := by
  classical
  refine ⟨fun i=>nativeCoreSphereRead C b J i 2 z,?_,
    all_boundary_chains_are_sums_of_their_exact_angular_readings C b hb sep J z⟩
  intro i
  rw [native_core_sphere_read_commutes_with_the_true_triangle_boundary C b hb sep J i z,hz,map_zero]

/-- The sphere checks needed to kill the genuine ordinary obstruction
cochain. Nullity of the same compact pair's relative homology is still
the separate Poincaré–Lefschetz step. The tests on the angular spheres
are against actual cycles, not against an assumed one-cell surrogate. -/
theorem the_original_boundary_pair_kills_any_native_closed_obstruction_once_its_actual_cut_spheres_do
    (rel : (nativeRelativeDel2 (nativeActualCoreBoundary C b J)).ker ≤
      (nativeRelativeDel3 (nativeActualCoreBoundary C b J)).range)
    (q : NativeChain K 2→ₗ[ZMod 2]ZMod 2)
    (cocycle : ∀ z,q (nativeDel3 K z)=0)
    (sphere : ∀ (i : J) (z : NativeChain A 2),nativeDel2 A z=0→
      q (nativeSubspacePush (nativeActualCoreBoundary C b J) 2
        (nativeChainPush (nativeCoreSphereInclusion C b hb sep J i) 2 z))=0) :
    ∃ e : NativeChain K 1→ₗ[ZMod 2]ZMod 2,e.comp (nativeDel2 K)=q := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply EMClassification.Tod3.SpinObstructionPoly.linear_functional_coboundary_of_kills_cycles
  intro z hz
  obtain ⟨u,hu,w,hw⟩ := native_boundary_cycles_cover_absolute_two_classes_of_the_same_pair
    (nativeActualCoreBoundary C b J) rel z hz
  obtain ⟨v,hv,vu⟩ :=
    the_real_boundary_two_cycle_is_the_sum_of_true_cycles_in_each_of_its_own_original_cut_spheres
      C b hb sep J u hu
  change q z=0
  rw [hw,map_add,cocycle,add_zero,vu,map_sum,map_sum]
  exact Finset.sum_eq_zero (fun i _=>sphere i (v i) (hv i))

#print axioms the_real_boundary_two_cycle_is_the_sum_of_true_cycles_in_each_of_its_own_original_cut_spheres
#print axioms the_original_boundary_pair_kills_any_native_closed_obstruction_once_its_actual_cut_spheres_do
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
