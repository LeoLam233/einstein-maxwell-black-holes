import C30RSeatSpin.OriginalPhysicalLocalRelativeSecondHomologyVanishesInTheContractibleRoom

/-! The genuine singular complex in arbitrary positive degree, using the
same standard simplex, same original subspace push, and the exact
Mathlib singular differential.  It supplies the actual fourth boundary
and true contraction to read local three-dimensional orientation. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set CategoryTheory Limits Opposite
open scoped Simplicial Topology BigOperators
noncomputable section
set_option autoImplicit false

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private abbrev originalDegreeCoeff : ModuleCat.{u} (ZMod 2) :=
  ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))
private abbrev originalDegreeSingular (X : Type u) [TopologicalSpace X] :=
  TopCat.toSSet.obj (TopCat.of X)
private abbrev originalDegreeSComplex (X : Type u) [TopologicalSpace X] :=
  (originalDegreeSingular X).chainComplex originalDegreeCoeff
private abbrev originalDegreeSMap (f : C(X,Y)) :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) originalDegreeCoeff

def originalStandardDegreeBoundary (X : Type u) [TopologicalSpace X] (n : ℕ) :
    NativeChain X (n+1) →ₗ[ZMod 2] NativeChain X n :=
  Finsupp.lsum (ZMod 2) (fun p=>LinearMap.toSpanSingleton (ZMod 2) (NativeChain X n)
    (∑ i : Fin (n+2),nativeGenerator (p.comp (nativeFace i))))

theorem original_standard_degree_boundary_reads_the_genuine_sum_of_faces
    (n : ℕ) (p : C(NativeSimplex (n+1),X)) :
    originalStandardDegreeBoundary X n (nativeGenerator p)=
    ∑ i : Fin (n+2),nativeGenerator (p.comp (nativeFace i)) := by
  rw [originalStandardDegreeBoundary,nativeGenerator,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply_one]

theorem original_standard_degree_boundary_reads_the_same_stock_singular_boundary
    (n : ℕ) (z : NativeChain X (n+1)) :
    ((originalDegreeSComplex X).d (n+1) n).hom (originalOrdinaryChainToMathlib (n+1) z)=
      originalOrdinaryChainToMathlib n (originalStandardDegreeBoundary X n z) := by
  have h : ((originalDegreeSComplex X).d (n+1) n).hom.comp
      (originalOrdinaryChainToMathlib (n+1)).toLinearMap=
    (originalOrdinaryChainToMathlib n).toLinearMap.comp (originalStandardDegreeBoundary X n) := by
    apply Finsupp.lhom_ext
    intro p r
    have repr : Finsupp.single p r=r • nativeGenerator p := by simp [nativeGenerator,Finsupp.smul_single]
    rw [repr,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,
      original_standard_degree_boundary_reads_the_genuine_sum_of_faces,map_sum]
    exact (pinnedOriginalChainProof% stockDelGenerator) p
  exact LinearMap.congr_fun h z

theorem original_standard_degree_boundary_two_is_the_same_native_boundary (z : NativeChain X 2) :
    originalStandardDegreeBoundary X 1 z=nativeDel2 X z := by
  apply (originalOrdinaryChainToMathlib 1).injective
  exact (original_standard_degree_boundary_reads_the_same_stock_singular_boundary 1 z).symm.trans
    ((pinnedOriginalChainProof% stockDel2) z)

theorem original_standard_degree_boundary_three_is_the_same_native_boundary (z : NativeChain X 3) :
    originalStandardDegreeBoundary X 2 z=nativeDel3 X z := by
  apply (originalOrdinaryChainToMathlib 2).injective
  exact (original_standard_degree_boundary_reads_the_same_stock_singular_boundary 2 z).symm.trans
    ((pinnedOriginalChainProof% stockDel3) z)

theorem original_standard_degree_boundary_pushes_each_same_real_face
    (f : C(X,Y)) (n : ℕ) (z : NativeChain X (n+1)) :
    originalStandardDegreeBoundary Y n (nativeChainPush f (n+1) z)=
      nativeChainPush f n (originalStandardDegreeBoundary X n z) := by
  have h : (originalStandardDegreeBoundary Y n).comp (nativeChainPush f (n+1))=
      (nativeChainPush f n).comp (originalStandardDegreeBoundary X n) := by
    apply Finsupp.lhom_ext
    intro p r
    have repr : Finsupp.single p r=r • nativeGenerator p := by simp [nativeGenerator,Finsupp.smul_single]
    rw [repr,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,nativeChainPush_on_generator,
      original_standard_degree_boundary_reads_the_genuine_sum_of_faces,map_sum,ContinuousMap.comp_assoc]
  exact LinearMap.congr_fun h z

theorem original_standard_degree_two_successive_boundaries_are_zero
    (n : ℕ) (z : NativeChain X (n+2)) :
    originalStandardDegreeBoundary X n (originalStandardDegreeBoundary X (n+1) z)=0 := by
  apply (originalOrdinaryChainToMathlib n).injective
  rw [←original_standard_degree_boundary_reads_the_same_stock_singular_boundary,
    ←original_standard_degree_boundary_reads_the_same_stock_singular_boundary,map_zero]
  have h := (originalDegreeSComplex X).d_comp_d (n+2) (n+1) n
  exact congrArg (fun f : (originalDegreeSComplex X).X (n+2) ⟶ (originalDegreeSComplex X).X n =>
    f.hom (originalOrdinaryChainToMathlib (n+2) z)) h

open Lean in
macro "pinnedOriginalSingularMapProof%" last:ident : term => do
  let mod := Name.num `_private.C30RSeatSpin.OriginalPhysicalSingularCochainRespectsTheOriginalCollarDeformation 0
  let ns := `EMClassification.Tod3.SpinObstruction.C30RSeatSpin
  pure (mkCIdent (mod ++ ns ++ last.getId))

theorem the_actual_original_singular_homotopy_is_read_on_every_genuine_positive_degree_cycle
    {f g : C(X,Y)} (H : f.Homotopy g) (n : ℕ) (z : NativeChain X (n+1))
    (hz : originalStandardDegreeBoundary X n z=0) :
    ∃ w : NativeChain Y (n+2),nativeChainPush f (n+1) z=
      originalStandardDegreeBoundary Y (n+1) w+nativeChainPush g (n+1) z := by
  let K : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H
  let L : Homotopy (originalDegreeSMap f) (originalDegreeSMap g) :=
    K.toSSet.chainComplexMap originalDegreeCoeff
  let w := (originalOrdinaryChainToMathlib (n+2)).symm
    ((L.hom (n+1) (n+2)).hom (originalOrdinaryChainToMathlib (n+1) z))
  refine ⟨w,(originalOrdinaryChainToMathlib (n+1)).injective ?_⟩
  rw [map_add,←original_standard_degree_boundary_reads_the_same_stock_singular_boundary]
  have hw : originalOrdinaryChainToMathlib (n+2) w=
      (L.hom (n+1) (n+2)).hom (originalOrdinaryChainToMathlib (n+1) z) := LinearEquiv.apply_symm_apply _ _
  rw [hw,← (pinnedOriginalSingularMapProof% real_stock_homology_chain_map_reads_native_push)]
  rw [← (pinnedOriginalSingularMapProof% real_stock_homology_chain_map_reads_native_push)]
  have comm := L.comm (n+1)
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+2) (n+1) from rfl)] at comm
  have h := congrArg (fun v : (originalDegreeSComplex X).X (n+1) ⟶
      (originalDegreeSComplex Y).X (n+1)=>v.hom (originalOrdinaryChainToMathlib (n+1) z)) comm
  change ((originalDegreeSMap f).f (n+1)).hom (originalOrdinaryChainToMathlib (n+1) z)=
    (L.hom n (n+1)).hom (((originalDegreeSComplex X).d (n+1) n).hom
      (originalOrdinaryChainToMathlib (n+1) z))+
    ((originalDegreeSComplex Y).d (n+2) (n+1)).hom
      ((L.hom (n+1) (n+2)).hom (originalOrdinaryChainToMathlib (n+1) z))+
    ((originalDegreeSMap g).f (n+1)).hom (originalOrdinaryChainToMathlib (n+1) z) at h
  rw [original_standard_degree_boundary_reads_the_same_stock_singular_boundary,hz,map_zero,map_zero,zero_add] at h
  exact h

open Lean in
macro "pinnedOriginalContractionProof%" last:ident : term => do
  let mod := Name.num `_private.C30RSeatSpin.OriginalPhysicalLocalRelativeSecondHomologyVanishesInTheContractibleRoom 0
  let ns := `EMClassification.Tod3.SpinObstruction.C30RSeatSpin
  pure (mkCIdent (mod ++ ns ++ last.getId))

theorem the_actual_contraction_of_the_original_room_fills_every_real_mod_two_absolute_three_cycle
    (b : X) (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X b))
    (z : NativeChain X 3) (hz : nativeDel3 X z=0) :
    ∃ w : NativeChain X 4,originalStandardDegreeBoundary X 3 w=z := by
  obtain ⟨r,hr⟩:=(pinnedOriginalContractionProof% a_constant_push_of_any_original_singular_chain_is_a_multiple_of_its_same_constant_generator) b 3 z
  let c (n : ℕ) := ContinuousMap.const (NativeSimplex n) b
  have hc : originalStandardDegreeBoundary X 3 (nativeGenerator (c 4))=nativeGenerator (c 3) := by
    rw [original_standard_degree_boundary_reads_the_genuine_sum_of_faces]
    simp only [c,ContinuousMap.const_comp,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    let v : NativeChain X 3 := nativeGenerator (ContinuousMap.const (NativeSimplex 3) b)
    change (5:ℕ) • v=v
    rw [←Nat.cast_smul_eq_nsmul (ZMod 2),show ((5:ℕ):ZMod 2)=1 by decide,one_smul]
  obtain ⟨w,hw⟩:=the_actual_original_singular_homotopy_is_read_on_every_genuine_positive_degree_cycle H 2 z
    ((original_standard_degree_boundary_three_is_the_same_native_boundary z).trans hz)
  rw [(pinnedOriginalContractionProof% actual_original_native_id_acts_on_the_same_chain),hr] at hw
  refine ⟨w+r • nativeGenerator (c 4),?_⟩
  rw [map_add,map_smul,hc]
  exact hw.symm

#print axioms original_standard_degree_boundary_reads_the_same_stock_singular_boundary
#print axioms original_standard_degree_two_successive_boundaries_are_zero
#print axioms the_actual_original_singular_homotopy_is_read_on_every_genuine_positive_degree_cycle
#print axioms the_actual_contraction_of_the_original_room_fills_every_real_mod_two_absolute_three_cycle
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
