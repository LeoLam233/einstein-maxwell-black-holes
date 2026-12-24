import C30RSeatSpin.OriginalTruncatedCoreModTwoOrdinaryPairChain
import Mathlib.Geometry.Convex.ConvexSpace.AffineMap

/-! Affine chains in the **parameter** simplices of ordinary singular
homology. These continuous maps and their standard faces use the very same
StdSimplex as TopCat.toSSet. The cone boundary identity does not triangulate
the source manifold, and will only be used inside the parameter of a single
genuine singular generator and then sent to the original physical carrier. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Convexity Function
open scoped BigOperators Topology
noncomputable section
set_option autoImplicit false

variable {m n d : ℕ}

/-- Read the actual standard simplex with the supplied genuine parameter vertices. -/
def originalNativeAffineSimplex
    (v : Fin (m+1)→NativeSimplex n) : C(NativeSimplex m,NativeSimplex n) := by
  refine ⟨fun w=>w.iConvexComb v,?_⟩
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).continuous_iff.mpr
  apply continuous_pi
  intro j
  have read (w : NativeSimplex m) :
      (w.iConvexComb v).weights j=∑i,w.weights i*(v i).weights j := by
    have h : (w.iConvexComb v).weights=w.weights.sum (fun i r=>r • (v i).weights) := by
      simp [iConvexComb,Finsupp.sum_mapDomain_index,add_smul]
    have hf := Finsupp.sum_fintype w.weights (fun i (r : ℝ)=>r • (v i).weights)
      (fun i=>zero_smul ℝ (v i).weights)
    rw [h,hf]
    let L : (Fin (n+1)→₀ℝ)→ₗ[ℝ]ℝ := Finsupp.lapply j
    change L (∑ i,w.weights i • (v i).weights)=∑ i,L (w.weights i • (v i).weights)
    rw [map_sum]
  change Continuous (fun w : NativeSimplex m=>(w.iConvexComb v).weights j)
  simp only [read]
  apply continuous_finsetSum Finset.univ
  intro i _
  exact (StdSimplex.continuous_weights_apply ℝ i).mul (continuous_const (y:=(v i).weights j))

@[simp] theorem original_native_affine_simplex_reads_its_own_vertex
    (v : Fin (m+1)→NativeSimplex n) (i : Fin (m+1)) :
    originalNativeAffineSimplex v (StdSimplex.single i)=v i := by
  change (StdSimplex.single (R:=ℝ) i).iConvexComb v=v i
  simp

theorem original_native_affine_simplex_commutes_with_an_entire_standard_face_of_its_domain
    (v : Fin (m+2)→NativeSimplex n) (i : Fin (m+2)) :
    (originalNativeAffineSimplex v).comp (nativeFace i)=
      originalNativeAffineSimplex (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro w
  change (w.map i.succAbove).iConvexComb v=w.iConvexComb (v ∘ i.succAbove)
  rw [iConvexComb_map]
  rfl

theorem original_native_affine_simplex_commutes_with_an_entire_standard_face_of_its_range
    (v : Fin (m+1)→NativeSimplex n) (i : Fin (n+2)) :
    (nativeFace i).comp (originalNativeAffineSimplex v)=
      originalNativeAffineSimplex (fun j=>nativeFace i (v j)) := by
  apply ContinuousMap.ext
  intro w
  change (w.iConvexComb v).map i.succAbove=w.iConvexComb (StdSimplex.map i.succAbove ∘ v)
  exact map_iConvexComb w v

theorem original_native_affine_simplex_is_identity_for_the_original_standard_vertices (n : ℕ) :
    originalNativeAffineSimplex (fun i : Fin (n+1)=>StdSimplex.single i)=ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro w
  exact StdSimplex.iConvexComb_single w

theorem original_two_affine_reparametrizations_compose_on_the_same_genuine_simplex
    (v : Fin (m+1)→NativeSimplex n) (w : Fin (d+1)→NativeSimplex m) :
    (originalNativeAffineSimplex v).comp (originalNativeAffineSimplex w)=
      originalNativeAffineSimplex (fun j=>originalNativeAffineSimplex v (w j)) := by
  apply ContinuousMap.ext
  intro z
  exact (StdSimplex.affineMapMk (R:=ℝ) v).isAffineMap.map_iConvexComb z w

variable {T : Type*}
abbrev OriginalAffineVertexTable (T : Type*) (n : ℕ) := Fin (n+1)→T
abbrev OriginalAffineChain (T : Type*) (n : ℕ) := OriginalAffineVertexTable T n →₀ ZMod 2

def originalAffineGenerator {n : ℕ} (s : OriginalAffineVertexTable T n) : OriginalAffineChain T n :=
  Finsupp.single s 1

def originalAffineBoundary (T : Type*) (n : ℕ) :
    OriginalAffineChain T (n+1) →ₗ[ZMod 2] OriginalAffineChain T n :=
  Finsupp.lsum (ZMod 2) (fun s=>LinearMap.toSpanSingleton (ZMod 2) _
    (∑i : Fin (n+2),originalAffineGenerator (s ∘ i.succAbove)))

@[simp] theorem originalAffineBoundary_generator {n : ℕ} (s : OriginalAffineVertexTable T (n+1)) :
    originalAffineBoundary T n (originalAffineGenerator s)=
      ∑i : Fin (n+2),originalAffineGenerator (s ∘ i.succAbove) := by
  rw [originalAffineBoundary,originalAffineGenerator,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply_one]

def originalAffineCone (a : T) (n : ℕ) :
    OriginalAffineChain T n →ₗ[ZMod 2] OriginalAffineChain T (n+1) :=
  Finsupp.lsum (ZMod 2) (fun s=>LinearMap.toSpanSingleton (ZMod 2) _
    (originalAffineGenerator (Fin.cons a s)))

@[simp] theorem originalAffineCone_generator {n : ℕ} (a : T) (s : OriginalAffineVertexTable T n) :
    originalAffineCone a n (originalAffineGenerator s)=originalAffineGenerator (Fin.cons a s) := by
  rw [originalAffineCone,originalAffineGenerator,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply_one]

private theorem original_affine_cone_zero_is_same_ordered_table {n : ℕ}
    (a : T) (s : OriginalAffineVertexTable T n) :
    Fin.cons a s ∘ (0 : Fin (n+2)).succAbove=s := by
  funext i
  simp

private theorem original_affine_cone_succ_face_keeps_the_same_vertex_and_omits_the_actual_old_label
    {n : ℕ} (a : T) (s : OriginalAffineVertexTable T (n+1)) (i : Fin (n+2)) :
    Fin.cons a s ∘ i.succ.succAbove=Fin.cons a (s ∘ i.succAbove) := by
  funext k
  refine Fin.cases ?_ (fun j=>?_) k
  · simp only [Function.comp_apply,Fin.succ_succAbove_zero,Fin.cons_zero]
  · simp only [Function.comp_apply,Fin.succ_succAbove_succ,Fin.cons_succ]

theorem original_native_mod_two_cone_boundary_is_the_same_chain_plus_the_cone_on_its_own_boundary
    (a : T) (n : ℕ) (z : OriginalAffineChain T (n+1)) :
    originalAffineBoundary T (n+1) (originalAffineCone a (n+1) z)=
      z+originalAffineCone a n (originalAffineBoundary T n z) := by
  have eq : (originalAffineBoundary T (n+1)).comp (originalAffineCone a (n+1))=
      LinearMap.id+(originalAffineCone a n).comp (originalAffineBoundary T n) := by
    apply Finsupp.lhom_ext
    intro s r
    have w : Finsupp.single s r=r • originalAffineGenerator s := by simp [originalAffineGenerator,Finsupp.smul_single]
    rw [w,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.id_apply,originalAffineCone_generator,
      originalAffineBoundary_generator]
    rw [Fin.sum_univ_succ,map_sum]
    simp only [original_affine_cone_zero_is_same_ordered_table,
      original_affine_cone_succ_face_keeps_the_same_vertex_and_omits_the_actual_old_label,originalAffineCone_generator]
  exact DFunLike.congr_fun eq z

section
variable {X : Type*} [TopologicalSpace X]

/-- No equality imposed on the original simplex map itself. Every vertex
table gives one actual singular composition with that same map. -/
def affineChainOnTheSameOriginalSingularMap (s : C(NativeSimplex d,X)) {n : ℕ} :
    OriginalAffineChain (NativeSimplex d) n →ₗ[ZMod 2] NativeChain X n :=
  Finsupp.lsum (ZMod 2) (fun v=>LinearMap.toSpanSingleton (ZMod 2) _
    (nativeGenerator (s.comp (originalNativeAffineSimplex v))))

@[simp] theorem affineChainOnTheSameOriginalSingularMap_generator
    (s : C(NativeSimplex d,X)) (v : OriginalAffineVertexTable (NativeSimplex d) n) :
    affineChainOnTheSameOriginalSingularMap s (originalAffineGenerator v)=
      nativeGenerator (s.comp (originalNativeAffineSimplex v)) := by
  rw [affineChainOnTheSameOriginalSingularMap,originalAffineGenerator,Finsupp.lsum_single,
    LinearMap.toSpanSingleton_apply_one]

theorem original_native_singular_triangle_affine_chain_boundary_is_the_identical_two_boundary
    (s : C(NativeSimplex d,X)) (z : OriginalAffineChain (NativeSimplex d) 2) :
    nativeDel2 X (affineChainOnTheSameOriginalSingularMap s z)=
      affineChainOnTheSameOriginalSingularMap s (originalAffineBoundary _ 1 z) := by
  have subnegative (x y : NativeChain X 1) : x-y=x+y := by
    have h : -y=y := by
      ext t
      change -(y t)=y t
      have all : ∀ q : ZMod 2,-q=q := by decide
      exact all _
    rw [sub_eq_add_neg,h]
  have F (v : OriginalAffineVertexTable (NativeSimplex d) 2) (i : Fin 3) :
      (s.comp (originalNativeAffineSimplex v)).comp (singularTriangleFace i)=
        s.comp (originalNativeAffineSimplex (v ∘ i.succAbove)) := by
    change s.comp ((originalNativeAffineSimplex v).comp (nativeFace i))=_
    rw [original_native_affine_simplex_commutes_with_an_entire_standard_face_of_its_domain]
  have a : (nativeDel2 X).comp (affineChainOnTheSameOriginalSingularMap s)=
      (affineChainOnTheSameOriginalSingularMap s).comp (originalAffineBoundary (NativeSimplex d) 1) := by
    apply Finsupp.lhom_ext
    intro v r
    have w : Finsupp.single v r=r • originalAffineGenerator v := by simp [originalAffineGenerator,Finsupp.smul_single]
    rw [w,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,affineChainOnTheSameOriginalSingularMap_generator,
      nativeDel2_on_pointed_simplex,F,originalAffineBoundary_generator,map_sum,subnegative]
    rw [Fin.sum_univ_three]
    ac_rfl
  exact DFunLike.congr_fun a z

theorem original_native_singular_tetrahedron_affine_chain_boundary_is_the_identical_three_boundary
    (s : C(NativeSimplex d,X)) (z : OriginalAffineChain (NativeSimplex d) 3) :
    nativeDel3 X (affineChainOnTheSameOriginalSingularMap s z)=
      affineChainOnTheSameOriginalSingularMap s (originalAffineBoundary _ 2 z) := by
  have subnegative (x y : NativeChain X 2) : x-y=x+y := by
    have h : -y=y := by
      ext t
      change -(y t)=y t
      have all : ∀ q : ZMod 2,-q=q := by decide
      exact all _
    rw [sub_eq_add_neg,h]
  have F (v : OriginalAffineVertexTable (NativeSimplex d) 3) (i : Fin 4) :
      (s.comp (originalNativeAffineSimplex v)).comp (nativeFace i)=
        s.comp (originalNativeAffineSimplex (v ∘ i.succAbove)) := by
    change s.comp ((originalNativeAffineSimplex v).comp (nativeFace i))=_
    rw [original_native_affine_simplex_commutes_with_an_entire_standard_face_of_its_domain]
  have a : (nativeDel3 X).comp (affineChainOnTheSameOriginalSingularMap s)=
      (affineChainOnTheSameOriginalSingularMap s).comp (originalAffineBoundary (NativeSimplex d) 2) := by
    apply Finsupp.lhom_ext
    intro v r
    have w : Finsupp.single v r=r • originalAffineGenerator v := by simp [originalAffineGenerator,Finsupp.smul_single]
    rw [w,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,affineChainOnTheSameOriginalSingularMap_generator,
      nativeDel3_on_pointed_simplex,F,originalAffineBoundary_generator,map_sum,subnegative]
    rw [Fin.sum_univ_four]
  exact DFunLike.congr_fun a z
end

#print axioms original_native_mod_two_cone_boundary_is_the_same_chain_plus_the_cone_on_its_own_boundary
#print axioms original_native_singular_triangle_affine_chain_boundary_is_the_identical_two_boundary
#print axioms original_native_singular_tetrahedron_affine_chain_boundary_is_the_identical_three_boundary
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
