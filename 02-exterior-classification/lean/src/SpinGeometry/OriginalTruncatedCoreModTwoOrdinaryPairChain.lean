import C30RSeatSpin.OriginalTruncatedCoreModTwoSingularFirstCohomology
import integration_tod3.SpinActualTheOriginalTruncatedCoreHasItsOwnInwardHalfSpaceAtEveryGenuineSphericalCutR3
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Field.ZMod

/-! The ordinary mod-two singular chains of the original compact spatial
truncation and of its actual boundary. No triangulation, replacement core,
or vanishing of relative \(H_2\) is presumed. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Convexity Function
noncomputable section
set_option autoImplicit false

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

abbrev NativeSimplex (n : ℕ) := StdSimplex ℝ (Fin (n+1))
abbrev NativeChain (X : Type*) [TopologicalSpace X] (n : ℕ) :=
  C(NativeSimplex n,X) →₀ ZMod 2
abbrev NativeVertices (X : Type*) := X →₀ ZMod 2

def nativeGenerator {n : ℕ} (s : C(NativeSimplex n,X)) : NativeChain X n :=
  Finsupp.single s 1

/-- Same inclusion of the standard face as in the ordinary singular complex. -/
def nativeFace {n : ℕ} (i : Fin (n+2)) : C(NativeSimplex n,NativeSimplex (n+1)) :=
  ⟨StdSimplex.map i.succAbove, StdSimplex.continuous_map ℝ i.succAbove⟩

private theorem generator_ext {n : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {f g : NativeChain X n →ₗ[ZMod 2] M}
    (eq : ∀ s,f (nativeGenerator s)=g (nativeGenerator s)) : f=g := by
  apply Finsupp.lhom_ext
  intro s a
  have h : Finsupp.single s a=a • nativeGenerator s := by
    simp [nativeGenerator,Finsupp.smul_single]
  rw [h,map_smul,map_smul,eq]

private def nativeLift {n : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (f : C(NativeSimplex n,X) → M) : NativeChain X n →ₗ[ZMod 2] M :=
  Finsupp.lsum (ZMod 2) (fun s=>LinearMap.toSpanSingleton (ZMod 2) M (f s))

private theorem nativeLift_generator {n : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (f : C(NativeSimplex n,X) → M) (s : C(NativeSimplex n,X)) :
    nativeLift f (nativeGenerator s)=f s := by
  rw [nativeLift,nativeGenerator,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply_one]

def nativeDel1 (X : Type*) [TopologicalSpace X] : NativeChain X 1 →ₗ[ZMod 2] NativeVertices X :=
  nativeLift (fun s=>Finsupp.single (s (StdSimplex.single 1)) 1 -
    Finsupp.single (s (StdSimplex.single 0)) 1)

def nativeDel2 (X : Type*) [TopologicalSpace X] : NativeChain X 2 →ₗ[ZMod 2] NativeChain X 1 :=
  nativeLift (fun s=>nativeGenerator (s.comp (singularTriangleFace 2)) +
    nativeGenerator (s.comp (singularTriangleFace 0)) -
    nativeGenerator (s.comp (singularTriangleFace 1)))

def nativeDel3 (X : Type*) [TopologicalSpace X] : NativeChain X 3 →ₗ[ZMod 2] NativeChain X 2 :=
  nativeLift (fun s=>nativeGenerator (s.comp (nativeFace 0)) -
    nativeGenerator (s.comp (nativeFace 1)) + nativeGenerator (s.comp (nativeFace 2)) -
    nativeGenerator (s.comp (nativeFace 3)))

@[simp] theorem nativeDel1_on_pointed_simplex (s : C(NativeSimplex 1,X)) :
    nativeDel1 X (nativeGenerator s)=Finsupp.single (s (StdSimplex.single 1)) 1 -
    Finsupp.single (s (StdSimplex.single 0)) 1 := nativeLift_generator _ s

@[simp] theorem nativeDel2_on_pointed_simplex (s : C(NativeSimplex 2,X)) :
    nativeDel2 X (nativeGenerator s)=nativeGenerator (s.comp (singularTriangleFace 2)) +
    nativeGenerator (s.comp (singularTriangleFace 0)) -
    nativeGenerator (s.comp (singularTriangleFace 1)) := nativeLift_generator _ s

@[simp] theorem nativeDel3_on_pointed_simplex (s : C(NativeSimplex 3,X)) :
    nativeDel3 X (nativeGenerator s)=nativeGenerator (s.comp (nativeFace 0)) -
    nativeGenerator (s.comp (nativeFace 1)) + nativeGenerator (s.comp (nativeFace 2)) -
    nativeGenerator (s.comp (nativeFace 3)) := nativeLift_generator _ s

private theorem vertex_of_face (i : Fin 3) (j : Fin 2) :
    singularTriangleFace i (StdSimplex.single j)=StdSimplex.single (i.succAbove j) :=
  StdSimplex.map_single _ _

theorem nativeDel1_del2 (z : NativeChain X 2) : nativeDel1 X (nativeDel2 X z)=0 := by
  have H : (nativeDel1 X).comp (nativeDel2 X)=0 := by
    apply generator_ext
    intro s
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, nativeDel2_on_pointed_simplex,
      map_add,map_sub,nativeDel1_on_pointed_simplex,ContinuousMap.comp_apply]
    rw [vertex_of_face 2 1,vertex_of_face 2 0,vertex_of_face 0 1,vertex_of_face 0 0,
      vertex_of_face 1 1,vertex_of_face 1 0]
    have e00 : (0 : Fin 3).succAbove (0 : Fin 2)=1 := by decide
    have e01 : (0 : Fin 3).succAbove (1 : Fin 2)=2 := by decide
    have e10 : (1 : Fin 3).succAbove (0 : Fin 2)=0 := by decide
    have e11 : (1 : Fin 3).succAbove (1 : Fin 2)=2 := by decide
    have e20 : (2 : Fin 3).succAbove (0 : Fin 2)=0 := by decide
    have e21 : (2 : Fin 3).succAbove (1 : Fin 2)=1 := by decide
    rw [e00,e01,e10,e11,e20,e21]
    abel
  exact LinearMap.congr_fun H z

private theorem twice_face (i k : Fin 4) (j l : Fin 3)
    (same : ∀ t : Fin 2,i.succAbove (j.succAbove t)=k.succAbove (l.succAbove t)) :
    (nativeFace (n:=2) i).comp (singularTriangleFace j)
      = (nativeFace (n:=2) k).comp (singularTriangleFace l) := by
  have funsame : i.succAbove ∘ j.succAbove=k.succAbove ∘ l.succAbove := funext same
  apply ContinuousMap.ext
  intro z
  change StdSimplex.map i.succAbove (StdSimplex.map j.succAbove z)=
    StdSimplex.map k.succAbove (StdSimplex.map l.succAbove z)
  rw [← StdSimplex.map_comp, ← StdSimplex.map_comp, funsame]

theorem nativeDel2_del3 (z : NativeChain X 3) : nativeDel2 X (nativeDel3 X z)=0 := by
  have H : (nativeDel2 X).comp (nativeDel3 X)=0 := by
    apply generator_ext
    intro s
    simp only [LinearMap.comp_apply, LinearMap.zero_apply,nativeDel3_on_pointed_simplex,
      map_add,map_sub,nativeDel2_on_pointed_simplex,ContinuousMap.comp_assoc]
    have h01 := twice_face 0 1 0 0 (by intro t; fin_cases t <;> decide)
    have h02 := twice_face 0 2 1 0 (by intro t; fin_cases t <;> decide)
    have h03 := twice_face 0 3 2 0 (by intro t; fin_cases t <;> decide)
    have h12 := twice_face 1 2 1 1 (by intro t; fin_cases t <;> decide)
    have h13 := twice_face 1 3 2 1 (by intro t; fin_cases t <;> decide)
    have h23 := twice_face 2 3 2 2 (by intro t; fin_cases t <;> decide)
    rw [h01,h02,h03,h12,h13,h23]
    abel
  exact LinearMap.congr_fun H z

/-- Every actual finite singular one-cycle in a simply connected space is
an ordinary finite two-boundary, with the mod-two coefficients used for Spin. -/
theorem native_mod_two_one_cycles_bound [SimplyConnectedSpace X]
    (z : NativeChain X 1) (hz : nativeDel1 X z=0) :
    ∃ w : NativeChain X 2, nativeDel2 X w=z := by
  classical
  let W := (nativeDel2 X).range
  by_contra h
  have zn : W.mkQ z≠0 := by
    intro e
    apply h
    have mem : z∈LinearMap.ker W.mkQ := e
    rw [Submodule.ker_mkQ] at mem
    exact LinearMap.mem_range.mp mem
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) zn
  let L : NativeChain X 1 →ₗ[ZMod 2] ZMod 2 := φ.comp W.mkQ
  let a : C(SingularSegment,X)→ZMod 2 := fun p=>L (nativeGenerator p)
  have van (v : NativeChain X 2) : L (nativeDel2 X v)=0 := by
    have hm : nativeDel2 X v∈W := ⟨v,rfl⟩
    have hm' : nativeDel2 X v∈LinearMap.ker W.mkQ := by simpa only [Submodule.ker_mkQ]
    exact (congrArg φ hm').trans (map_zero φ)
  have closed : IsSingularModTwoOneCocycle a := by
    intro s
    apply sub_eq_zero.mp
    simpa only [nativeDel2_on_pointed_simplex,map_add,map_sub,a] using van (nativeGenerator s)
  obtain ⟨b,hb⟩ :=
    the_mod_two_singular_one_cocycle_on_the_actual_simply_connected_space_is_its_vertex_coboundary a closed
  let B : NativeVertices X→ₗ[ZMod 2] ZMod 2 :=
    Finsupp.lsum (ZMod 2) (fun x=>LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) (b x))
  have eval (x : X) : B (Finsupp.single x 1)=b x := by
    change (Finsupp.lsum (ZMod 2)
      (fun x=>LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) (b x))) (Finsupp.single x 1)=_
    rw [Finsupp.lsum_single,LinearMap.toSpanSingleton_apply_one]
  have heq : L=B.comp (nativeDel1 X) := by
    apply generator_ext
    intro s
    change a s=B (nativeDel1 X (nativeGenerator s))
    rw [hb,nativeDel1_on_pointed_simplex,map_sub,eval,eval]
  apply hφ
  change L z=0
  rw [heq,LinearMap.comp_apply,hz,map_zero]

/-- Push a chain by composition of the actual singular maps. -/
def nativeChainPush (f : C(X,Y)) (n : ℕ) : NativeChain X n →ₗ[ZMod 2] NativeChain Y n :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun s=>f.comp s)

@[simp] theorem nativeChainPush_on_generator (f : C(X,Y)) {n : ℕ} (s : C(NativeSimplex n,X)) :
    nativeChainPush f n (nativeGenerator s)=nativeGenerator (f.comp s) := by
  simp [nativeChainPush,nativeGenerator,Finsupp.mapDomain_single]

theorem nativeChainPush_injective (f : C(X,Y)) (hf : Injective f) (n : ℕ) :
    Injective (nativeChainPush f n) := by
  change Injective (Finsupp.mapDomain fun (s : C(NativeSimplex n,X))=>f.comp s)
  apply Finsupp.mapDomain_injective
  intro s t eq
  apply ContinuousMap.ext
  intro z
  exact hf (congrArg (fun p : C(NativeSimplex n,Y)=>p z) eq)

theorem nativeDel2_push (f : C(X,Y)) (z : NativeChain X 2) :
    nativeDel2 Y (nativeChainPush f 2 z)=nativeChainPush f 1 (nativeDel2 X z) := by
  have h : (nativeDel2 Y).comp (nativeChainPush f 2)=
      (nativeChainPush f 1).comp (nativeDel2 X) := by
    apply generator_ext
    intro s
    simp only [LinearMap.comp_apply,nativeChainPush_on_generator,nativeDel2_on_pointed_simplex,
      map_add,map_sub,ContinuousMap.comp_assoc]
  exact LinearMap.congr_fun h z

theorem nativeDel3_push (f : C(X,Y)) (z : NativeChain X 3) :
    nativeDel3 Y (nativeChainPush f 3 z)=nativeChainPush f 2 (nativeDel3 X z) := by
  have h : (nativeDel3 Y).comp (nativeChainPush f 3)=
      (nativeChainPush f 2).comp (nativeDel3 X) := by
    apply generator_ext
    intro s
    simp only [LinearMap.comp_apply,nativeChainPush_on_generator,nativeDel3_on_pointed_simplex,
      map_add,map_sub,ContinuousMap.comp_assoc]
  exact LinearMap.congr_fun h z

def nativeSubspacePush (B : Set X) (n : ℕ) : NativeChain B n →ₗ[ZMod 2] NativeChain X n :=
  nativeChainPush ⟨Subtype.val,continuous_subtype_val⟩ n

abbrev NativeRelativeChain (B : Set X) (n : ℕ) :=
  NativeChain X n ⧸ (nativeSubspacePush B n).range

def nativeRelativeDel2 (B : Set X) : NativeRelativeChain B 2 →ₗ[ZMod 2] NativeRelativeChain B 1 :=
  Submodule.mapQ _ _ (nativeDel2 X) (by
    rintro z ⟨u,rfl⟩
    exact ⟨nativeDel2 B u,(nativeDel2_push ⟨Subtype.val,continuous_subtype_val⟩ u).symm⟩)

def nativeRelativeDel3 (B : Set X) : NativeRelativeChain B 3 →ₗ[ZMod 2] NativeRelativeChain B 2 :=
  Submodule.mapQ _ _ (nativeDel3 X) (by
    rintro z ⟨u,rfl⟩
    exact ⟨nativeDel3 B u,(nativeDel3_push ⟨Subtype.val,continuous_subtype_val⟩ u).symm⟩)

theorem nativeRelativeDel2_del3 (B : Set X) (z : NativeRelativeChain B 3) :
    nativeRelativeDel2 B (nativeRelativeDel3 B z)=0 := by
  let A₃ := (nativeSubspacePush B 3).range
  obtain ⟨w,rfl⟩ := A₃.mkQ_surjective z
  change (nativeSubspacePush B 1).range.mkQ (nativeDel2 X (nativeDel3 X w))=0
  rw [nativeDel2_del3,map_zero]

/-- The exact pair-sequence step at degree two, on genuine singular chain
representatives. The vanishing of the relative term is the separate
topological obligation, not a property inferred from the notation. -/
theorem native_boundary_cycles_cover_absolute_two_classes_of_the_same_pair
    (B : Set X)
    (rel : (nativeRelativeDel2 B).ker ≤ (nativeRelativeDel3 B).range)
    (z : NativeChain X 2) (hz : nativeDel2 X z=0) :
    ∃ u : NativeChain B 2, nativeDel2 B u=0 ∧
      ∃ w : NativeChain X 3,z=nativeSubspacePush B 2 u+nativeDel3 X w := by
  let Q := (nativeSubspacePush B 2).range
  have iscycle : Q.mkQ z∈LinearMap.ker (nativeRelativeDel2 B) := by
    change (nativeSubspacePush B 1).range.mkQ (nativeDel2 X z)=0
    rw [hz,map_zero]
  obtain ⟨w₀,hw₀⟩ := rel iscycle
  obtain ⟨w,rfl⟩ := (nativeSubspacePush B 3).range.mkQ_surjective w₀
  change Q.mkQ (nativeDel3 X w)=Q.mkQ z at hw₀
  have member : z-nativeDel3 X w∈Q := by
    have hk : z-nativeDel3 X w∈LinearMap.ker Q.mkQ := by
      change Q.mkQ (z-nativeDel3 X w)=0
      rw [map_sub,hw₀,sub_self]
    simpa only [Submodule.ker_mkQ] using hk
  obtain ⟨u,hu⟩ := member
  have uid : nativeSubspacePush B 2 u+nativeDel3 X w=z := by
    rw [hu,sub_add_cancel]
  have p : Injective (nativeSubspacePush B 1) :=
    nativeChainPush_injective ⟨Subtype.val,continuous_subtype_val⟩ Subtype.val_injective 1
  refine ⟨u, p ?_,w,uid.symm⟩
  rw [map_zero]
  calc
    nativeSubspacePush B 1 (nativeDel2 B u) = nativeDel2 X (nativeSubspacePush B 2 u) :=
      (nativeDel2_push ⟨Subtype.val,continuous_subtype_val⟩ u).symm
    _ = 0 := by rw [hu,map_sub,hz,nativeDel2_del3,sub_zero]

variable {A I : Type*} [TopologicalSpace A]

/-- Precisely the actual frontier of the original truncation, regarded in
that same old core. Its geometric membership is bought by the original cut theorem. -/
def nativeActualCoreBoundary (C : I→ActualTopologicalProductCollar X A) (b : I→ℝ) (J : Finset I) :
    Set (actualCollarTruncationCore C b J) :=
  Subtype.val ⁻¹' frontier (actualCollarTruncationCore C b J)

theorem native_core_boundary_membership_is_an_original_cut_sphere
    [T2Space X] [CompactSpace A]
    (C : I→ActualTopologicalProductCollar X A) (b : I→ℝ) (hb : ∀ i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) (J : Finset I)
    (k : actualCollarTruncationCore C b J) :
    k∈nativeActualCoreBoundary C b J ↔ ∃ i∈J,k.val∈actualSpinNativeCutSphere (C i) (b i) (hb i) := by
  have h := (actual_spin_the_whole_truncation_is_closed_has_exactly_its_original_cut_spheres_as_boundary_and_no_two_boundary_labels_meet C b hb sep J).2.1
  change k.val∈frontier (actualCollarTruncationCore C b J) ↔ _
  rw [h]
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i.val,i.property,hi⟩
  · rintro ⟨i,hi,hit⟩
    exact ⟨⟨i,hi⟩,hit⟩

theorem the_same_original_truncation_pays_ordinary_first_chain_exactness_and_real_boundary_two_cycle_surjectivity_from_relative_exactness
    [SimplyConnectedSpace X]
    (C : I→ActualTopologicalProductCollar X A) (b : I→ℝ) (hb : ∀ i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) (J : Finset I) :
    let K := actualCollarTruncationCore C b J
    let B := nativeActualCoreBoundary C b J
    (∀ z : NativeChain K 1,nativeDel1 K z=0→∃ w : NativeChain K 2,nativeDel2 K w=z) ∧
    ((nativeRelativeDel2 B).ker ≤ (nativeRelativeDel3 B).range →
      ∀ z : NativeChain K 2,nativeDel2 K z=0→
        ∃ u : NativeChain B 2,nativeDel2 B u=0 ∧
          ∃ w : NativeChain K 3,z=nativeSubspacePush B 2 u+nativeDel3 K w) := by
  intro K B
  haveI : SimplyConnectedSpace K := actual_finite_physical_collars_keep_truncation_simply_connected C b hb sep J
  exact ⟨native_mod_two_one_cycles_bound,native_boundary_cycles_cover_absolute_two_classes_of_the_same_pair B⟩

#print axioms nativeDel1_del2
#print axioms nativeDel2_del3
#print axioms native_mod_two_one_cycles_bound
#print axioms nativeRelativeDel2_del3
#print axioms native_core_boundary_membership_is_an_original_cut_sphere
#print axioms the_same_original_truncation_pays_ordinary_first_chain_exactness_and_real_boundary_two_cycle_surjectivity_from_relative_exactness
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
