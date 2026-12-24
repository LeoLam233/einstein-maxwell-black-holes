import C30RSeatSpin.OriginalPhysicalTwoRoomRelativeChainsHaveTheirActualMayerVietorisOverlap

/-! Exact degree-zero singular augmentation from the same actual
point/edge complex. A real finite vertex chain can be filled inside
one path-connected physical component precisely when its mod-two
total vanishes. This provides the independent component readings
for the stereographic calculation of the actual circle H₁. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity unitInterval
open scoped BigOperators Topology
noncomputable section
set_option autoImplicit false

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def originalNativeVertexAugmentation (X : Type u) : NativeVertices X→ₗ[ZMod 2]ZMod 2 :=
  Finsupp.lsum (ZMod 2) fun _=>LinearMap.id

@[simp] theorem original_native_vertex_augmentation_at_one_genuine_point (x : X) (r : ZMod 2) :
    originalNativeVertexAugmentation X (Finsupp.single x r)=r := by
  rw [originalNativeVertexAugmentation,Finsupp.lsum_single,LinearMap.id_apply]

theorem the_original_native_vertex_augmentation_of_a_real_one_boundary_is_zero
    (z : NativeChain X 1) : originalNativeVertexAugmentation X (nativeDel1 X z)=0 := by
  have H : (originalNativeVertexAugmentation X).comp (nativeDel1 X)=0 := by
    apply Finsupp.lhom_ext
    intro p r
    have o : Finsupp.single p r = r • nativeGenerator p := by simp [nativeGenerator,Finsupp.smul_single]
    rw [o,map_smul]
    simp only [LinearMap.comp_apply,nativeDel1_on_pointed_simplex,map_sub,
      original_native_vertex_augmentation_at_one_genuine_point,sub_self,smul_zero,LinearMap.zero_apply]
  exact LinearMap.congr_fun H z

theorem the_original_vertex_augmentation_is_kept_by_the_same_continuous_push
    (f : C(X,Y)) (z : NativeVertices X) :
    originalNativeVertexAugmentation Y (originalNativeVertexPush f z)=originalNativeVertexAugmentation X z := by
  have H : (originalNativeVertexAugmentation Y).comp (originalNativeVertexPush f)=
      originalNativeVertexAugmentation X := by
    apply Finsupp.lhom_ext
    intro p r
    change originalNativeVertexAugmentation Y (Finsupp.mapDomain f (Finsupp.single p r))=
      originalNativeVertexAugmentation X (Finsupp.single p r)
    rw [Finsupp.mapDomain_single,original_native_vertex_augmentation_at_one_genuine_point,
      original_native_vertex_augmentation_at_one_genuine_point]
  exact LinearMap.congr_fun H z

def originalOneSimplexTime : C(NativeSimplex 1,I) :=
  ⟨fun t=>⟨t.weights 1,t.weights_nonneg 1,t.weights_apply_le_one 1⟩,
    (StdSimplex.continuous_weights_apply ℝ (1 : Fin 2)).subtype_mk _⟩

def originalNativeSimplexOfPath {x y : X} (p : Path x y) : C(NativeSimplex 1,X) :=
  p.toContinuousMap.comp originalOneSimplexTime

theorem the_genuine_original_path_as_one_simplex_has_its_actual_endpoints {x y : X} (p : Path x y) :
    originalNativeSimplexOfPath p (StdSimplex.single 0)=x ∧
      originalNativeSimplexOfPath p (StdSimplex.single 1)=y := by
  have l : originalOneSimplexTime (StdSimplex.single 0)=0 := by
    apply Subtype.ext
    change (StdSimplex.single (R:=ℝ) (0 : Fin 2)).weights 1=0
    simp [StdSimplex.single]
  have r : originalOneSimplexTime (StdSimplex.single 1)=1 := by
    apply Subtype.ext
    change (StdSimplex.single (R:=ℝ) (1 : Fin 2)).weights 1=1
    simp [StdSimplex.single]
  change p (originalOneSimplexTime (StdSimplex.single 0))=x ∧ p (originalOneSimplexTime (StdSimplex.single 1))=y
  exact ⟨by rw [l,p.source],by rw [r,p.target]⟩

theorem each_genuine_zero_total_vertex_chain_in_the_same_path_connected_space_is_its_own_actual_one_boundary
    [PathConnectedSpace X] (z : NativeVertices X) (hz : originalNativeVertexAugmentation X z=0) :
    ∃ c : NativeChain X 1,nativeDel1 X c=z := by
  let b : X := Classical.choice inferInstance
  let s (p : X) : C(NativeSimplex 1,X) := originalNativeSimplexOfPath (PathConnectedSpace.somePath b p)
  let Q : NativeVertices X→ₗ[ZMod 2]NativeChain X 1 :=
    Finsupp.lsum (ZMod 2) (fun p=>LinearMap.toSpanSingleton (ZMod 2) _ (nativeGenerator (s p)))
  let v : ZMod 2→ₗ[ZMod 2]NativeVertices X :=
    LinearMap.toSpanSingleton (ZMod 2) _ (Finsupp.single b 1)
  have h (p : X) : nativeDel1 X (nativeGenerator (s p))=Finsupp.single p 1-Finsupp.single b 1 := by
    have E := the_genuine_original_path_as_one_simplex_has_its_actual_endpoints (PathConnectedSpace.somePath b p)
    rw [nativeDel1_on_pointed_simplex]
    exact congrArg₂ (fun y x=>Finsupp.single y (1 : ZMod 2)-Finsupp.single x 1) E.2 E.1
  have H : (nativeDel1 X).comp Q=LinearMap.id-v.comp (originalNativeVertexAugmentation X) := by
    apply Finsupp.lhom_ext
    intro p r
    change nativeDel1 X ((Finsupp.lsum (ZMod 2) (fun t=>
        LinearMap.toSpanSingleton (ZMod 2) _ (nativeGenerator (s t)))) (Finsupp.single p r))=
      _
    rw [Finsupp.lsum_single,LinearMap.toSpanSingleton_apply,map_smul,h,smul_sub]
    simp only [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
      original_native_vertex_augmentation_at_one_genuine_point,v,LinearMap.toSpanSingleton_apply,
      Finsupp.smul_single,smul_eq_mul,mul_one]
  refine ⟨Q z,?_⟩
  have row := LinearMap.congr_fun H z
  change nativeDel1 X (Q z)=z-v (originalNativeVertexAugmentation X z) at row
  rw [hz,map_zero,sub_zero] at row
  exact row

theorem genuine_vertex_support_is_the_exact_original_subspace_push
    (U : Set X) (z : NativeVertices X) :
    z∈(originalNativeVertexPush (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X))).range ↔
      ∀x∈z.support,x∈U := by
  classical
  let inc : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩
  constructor
  · rintro ⟨w,rfl⟩
    intro x hx
    change x∈(Finsupp.mapDomain (Subtype.val : U→X) w).support at hx
    rw [Finsupp.mapDomain_support_of_injective (Subtype.val_injective : Injective (Subtype.val : U→X))] at hx
    obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hx
    exact p.property
  · intro hs
    have O : z=∑x∈z.support,Finsupp.single x (z x) := (Finsupp.sum_single z).symm
    rw [O]
    apply (originalNativeVertexPush inc).range.sum_mem
    intro x hx
    refine ⟨Finsupp.single ⟨x,hs x hx⟩ (z x),?_⟩
    change Finsupp.mapDomain (Subtype.val : U→X) (Finsupp.single ⟨x,hs x hx⟩ (z x))=_
    rw [Finsupp.mapDomain_single]

theorem an_actual_vertex_chain_inside_one_path_connected_subspace_fills_in_that_same_subspace_if_its_own_total_is_zero
    (U : Set X) [PathConnectedSpace U] (z : NativeVertices X) (inside : ∀x∈z.support,x∈U)
    (zero : originalNativeVertexAugmentation X z=0) :
    ∃ c∈originalChainIn U 1,nativeDel1 X c=z := by
  let inc : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨w,hw⟩:=(genuine_vertex_support_is_the_exact_original_subspace_push U z).2 inside
  have zW : originalNativeVertexAugmentation U w=0 := by
    rw [←the_original_vertex_augmentation_is_kept_by_the_same_continuous_push inc w,hw,zero]
  obtain ⟨c,hc⟩:=each_genuine_zero_total_vertex_chain_in_the_same_path_connected_space_is_its_own_actual_one_boundary w zW
  refine ⟨nativeSubspacePush U 1 c,⟨c,rfl⟩,?_⟩
  change nativeDel1 X (nativeChainPush inc 1 c)=z
  rw [original_true_one_boundary_pays_its_same_actual_two_endpoint_push,hc]
  exact hw

#print axioms the_original_native_vertex_augmentation_of_a_real_one_boundary_is_zero
#print axioms an_actual_vertex_chain_inside_one_path_connected_subspace_fills_in_that_same_subspace_if_its_own_total_is_zero
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
