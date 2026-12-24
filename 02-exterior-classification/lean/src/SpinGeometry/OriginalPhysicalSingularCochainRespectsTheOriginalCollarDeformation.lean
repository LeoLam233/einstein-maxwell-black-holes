import C30RSeatSpin.OriginalPhysicalCutSpheresEraseTheActualSingularSpinObstructionOnceTheirOwnRelativeGroupVanishes
import integration_tod3.SpinActualEveryFiniteFamilyOfOriginalCollarsStronglyRetractsSimultaneouslyToTheTrueCore
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-! Reuse Mathlib's *actual singular* chain homotopy on the very same
ordinary mod-two old chains. Its degree-two formula transfers a physical
spin obstruction coboundary from the true original compact cut along the
strict original collar deformation, without recapping or changing any
physical overlap map. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Convexity CategoryTheory Limits Opposite
open EMClassification.Tod3.SpinClifford
open scoped Simplicial BigOperators
noncomputable section
set_option autoImplicit false

universe u v
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private abbrev realF2Coefficient : ModuleCat.{u} (ZMod 2) :=
  ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))
private abbrev realStockSingular (X : Type u) [TopologicalSpace X] :=
  TopCat.toSSet.obj (TopCat.of X)
private abbrev realStockChain (X : Type u) [TopologicalSpace X] :=
  (realStockSingular X).chainComplex realF2Coefficient

private abbrev realStockMap (f : C(X,Y)) :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) realF2Coefficient

private def realStockSimplexEquiv (n : ℕ) :
    (realStockSingular X) _⦋n⦌ ≃ C(NativeSimplex n,X) :=
  (TopCat.of X).toSSetObjEquiv (op ⦋n⦌)

-- Spell the numeric slot of the existing, audited kernel declarations
-- as a Name, not as the ambiguous source token `0.E…`.
open Lean in
macro "pinnedOriginalChainProof%" last:ident : term => do
  let mod := Name.num `_private.C30RSeatSpin.OriginalPhysicalPairUsesStandardSingularRelativeHomology 0
  let ns := `EMClassification.Tod3.SpinObstruction.C30RSeatSpin
  pure (mkCIdent (mod ++ ns ++ last.getId))

private theorem real_stock_write_generator {n : ℕ} (s : C(NativeSimplex n,X)) :
    originalOrdinaryChainToMathlib n (nativeGenerator s)=
      ((realStockSingular X).ιChainComplex (R:=realF2Coefficient)
        ((realStockSimplexEquiv n).symm s)).hom (ULift.up 1) :=
  (pinnedOriginalChainProof% ordinaryChain_on_generator) s

private theorem real_stock_del2_reads (z : NativeChain X 2) :
    ((realStockChain X).d 2 1).hom (originalOrdinaryChainToMathlib 2 z)=
      originalOrdinaryChainToMathlib 1 (nativeDel2 X z) :=
  (pinnedOriginalChainProof% stockDel2) z

private theorem real_stock_del3_reads (z : NativeChain X 3) :
    ((realStockChain X).d 3 2).hom (originalOrdinaryChainToMathlib 3 z)=
      originalOrdinaryChainToMathlib 2 (nativeDel3 X z) :=
  (pinnedOriginalChainProof% stockDel3) z

private theorem real_stock_homology_chain_map_reads_native_push
    (f : C(X,Y)) (n : ℕ) (z : NativeChain X n) :
    ((realStockMap f).f n).hom (originalOrdinaryChainToMathlib n z)=
      originalOrdinaryChainToMathlib n (nativeChainPush f n z) := by
  have h : ((realStockMap f).f n).hom.comp (originalOrdinaryChainToMathlib n).toLinearMap=
      (originalOrdinaryChainToMathlib n).toLinearMap.comp (nativeChainPush f n) := by
    apply Finsupp.lhom_ext
    intro p a
    have t : Finsupp.single p a=a • nativeGenerator p := by simp [nativeGenerator,Finsupp.smul_single]
    rw [t,map_smul,map_smul]
    congr 1
    change ((realStockMap f).f n).hom (originalOrdinaryChainToMathlib n (nativeGenerator p))=
      originalOrdinaryChainToMathlib n (nativeChainPush f n (nativeGenerator p))
    rw [nativeChainPush_on_generator,real_stock_write_generator,real_stock_write_generator]
    have G := SSet.ι_chainComplexMap_f (realStockSingular X) (realStockSingular Y)
      (TopCat.toSSet.map (TopCat.ofHom f)) realF2Coefficient
      ((realStockSimplexEquiv n).symm p)
    have hmap : (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌)
      ((realStockSimplexEquiv n).symm p)=(realStockSimplexEquiv n).symm (f.comp p) := rfl
    have G' := G.trans (congrArg (fun q : realStockSingular Y _⦋n⦌=>
      (realStockSingular Y).ιChainComplex (R:=realF2Coefficient) q) hmap)
    exact congrArg (fun f : realF2Coefficient ⟶ (realStockChain Y).X n=>f.hom (ULift.up 1)) G'
  exact LinearMap.congr_fun h z

theorem actual_stock_singular_chain_homotopy_reads_the_identical_original_native_two_chain_homotopy
    {f g : C(X,Y)} (H : f.Homotopy g) :
    ∃ (u : NativeChain X 1 →ₗ[ZMod 2] NativeChain Y 2)
      (v : NativeChain X 2 →ₗ[ZMod 2] NativeChain Y 3),
      ∀ z,nativeChainPush f 2 z=
        u (nativeDel2 X z)+nativeDel3 Y (v z)+nativeChainPush g 2 z := by
  let K : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H
  let L : Homotopy (realStockMap f) (realStockMap g) := K.toSSet.chainComplexMap realF2Coefficient
  let E1 : NativeChain X 1 ≃ₗ[ZMod 2] (realStockChain X).X 1 := originalOrdinaryChainToMathlib 1
  let E2 : NativeChain X 2 ≃ₗ[ZMod 2] (realStockChain X).X 2 := originalOrdinaryChainToMathlib 2
  let D2 : NativeChain Y 2 ≃ₗ[ZMod 2] (realStockChain Y).X 2 := originalOrdinaryChainToMathlib 2
  let D3 : NativeChain Y 3 ≃ₗ[ZMod 2] (realStockChain Y).X 3 := originalOrdinaryChainToMathlib 3
  let u := D2.symm.toLinearMap.comp ((L.hom 1 2).hom.comp E1.toLinearMap)
  let v := D3.symm.toLinearMap.comp ((L.hom 2 3).hom.comp E2.toLinearMap)
  refine ⟨u,v,fun z=>D2.injective ?_⟩
  have P1 (z : NativeChain X 1) : D2 (u z)=(L.hom 1 2).hom (E1 z) := by
    change D2 (D2.symm ((L.hom 1 2).hom (E1 z)))=_
    rw [D2.apply_symm_apply]
  have P2 (z : NativeChain X 2) : D3 (v z)=(L.hom 2 3).hom (E2 z) := by
    change D3 (D3.symm ((L.hom 2 3).hom (E2 z)))=_
    rw [D3.apply_symm_apply]
  have cm := L.comm 2
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel 2 1 from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel 3 2 from rfl)] at cm
  have value := congrArg (fun w : (realStockChain X).X 2 ⟶ (realStockChain Y).X 2=>w.hom (E2 z)) cm
  change
    ((realStockMap f).f 2).hom (E2 z)=
      (L.hom 1 2).hom (((realStockChain X).d 2 1).hom (E2 z))+
        ((realStockChain Y).d 3 2).hom ((L.hom 2 3).hom (E2 z))+
        ((realStockMap g).f 2).hom (E2 z) at value
  change D2 (nativeChainPush f 2 z)=D2 (u (nativeDel2 X z)+nativeDel3 Y (v z)+nativeChainPush g 2 z)
  rw [map_add,map_add]
  change originalOrdinaryChainToMathlib 2 (nativeChainPush f 2 z)=D2 (u (nativeDel2 X z))+
    originalOrdinaryChainToMathlib 2 (nativeDel3 Y (v z))+
      originalOrdinaryChainToMathlib 2 (nativeChainPush g 2 z)
  rw [P1,←real_stock_del3_reads]
  change (originalOrdinaryChainToMathlib 2 (nativeChainPush f 2 z))=
    (L.hom 1 2).hom (originalOrdinaryChainToMathlib 1 (nativeDel2 X z))+
      ((realStockChain Y).d 3 2).hom (D3 (v z))+
      originalOrdinaryChainToMathlib 2 (nativeChainPush g 2 z)
  rw [P2,←real_stock_del2_reads,←real_stock_homology_chain_map_reads_native_push,
    ←real_stock_homology_chain_map_reads_native_push]
  exact value

private theorem original_native_id_push_keeps_every_real_generator {n : ℕ} (z : NativeChain X n) :
    nativeChainPush (ContinuousMap.id X) n z=z := by
  have h : nativeChainPush (ContinuousMap.id X) n=LinearMap.id := by
    apply Finsupp.lhom_ext
    intro s r
    have q : Finsupp.single s r=r • nativeGenerator s := by simp [nativeGenerator,Finsupp.smul_single]
    rw [q,map_smul,map_smul]
    simp only [LinearMap.id_apply,nativeChainPush_on_generator,ContinuousMap.id_comp]
  rw [h,LinearMap.id_apply]

theorem a_closed_native_singular_two_cochain_extends_its_actual_coboundary_along_the_same_original_retract
    (inc : C(Y,X)) (r : C(X,Y)) (H : (ContinuousMap.id X).Homotopy (inc.comp r))
    (q : NativeChain X 2 →ₗ[ZMod 2] ZMod 2) (closed : ∀z,q (nativeDel3 X z)=0)
    (a : NativeChain Y 1 →ₗ[ZMod 2]ZMod 2)
    (aPaid : a.comp (nativeDel2 Y)=q.comp (nativeChainPush inc 2)) :
    ∃ b : NativeChain X 1 →ₗ[ZMod 2]ZMod 2,b.comp (nativeDel2 X)=q := by
  obtain ⟨u,v,h⟩ := actual_stock_singular_chain_homotopy_reads_the_identical_original_native_two_chain_homotopy H
  refine ⟨q.comp u+a.comp (nativeChainPush r 1),?_⟩
  apply LinearMap.ext
  intro z
  have Eq := congrArg q (h z)
  rw [original_native_id_push_keeps_every_real_generator,map_add,map_add,closed,add_zero,
    actual_native_singular_chain_push_preserves_the_identical_continuous_composition inc r 2]
      at Eq
  change q z=q (u (nativeDel2 X z))+(q.comp (nativeChainPush inc 2)) (nativeChainPush r 2 z) at Eq
  rw [←aPaid,LinearMap.comp_apply,nativeDel2_push] at Eq
  exact Eq.symm

section
variable {Y' : Type u} {I : Type v} [TopologicalSpace Y'] [T2Space X] [CompactSpace Y']
variable {A : EMClassification.Tod3.SpinClifford.ActualSpatialMetricAtlas X}
variable {o : EMClassification.Tod3.RestHarmonic.RestActualSpatialClosedOrientedTwo A}
open EMClassification.Tod3.PairedGeometry EMClassification.Tod3.RestHarmonic
open scoped ContDiff Matrix

theorem the_same_actual_original_cut_and_its_relative_two_group_give_one_singular_coboundary_on_the_entire_unchanged_physical_carrier
    (P : ActualOriginalPhysicalSingularSpinChoices A o)
    (C : I→ActualTopologicalProductCollar X Y') (b : I→ℝ)
    (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) (J : Finset I)
    (rel : IsZero (originalRelativeSingularH2 (nativeActualCoreBoundary C b J)))
    (p : J→X)
    (same : ∀i y,actualOriginalCutSphereInItsUnchangedPhysicalCarrier C b hb sep J i y∈
      (A.chart (p i)).source)
    (unit : ∀ q x,x∈(A.chart q).target → o.sign q x*o.sign q x=1)
    (sym : ∀ q x,x∈(A.chart q).target→∀ i j,A.metric q x i j=A.metric q x j i)
    (pos : ∀ q x,x∈(A.chart q).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric q x) w)
    (diff : ∀ q r,ContDiffOn ℝ ∞ (A.transition q r)
      ((A.chart q).target∩(A.chart q).symm ⁻¹' (A.chart r).source)) :
    ∃ e : NativeChain X 1→ₗ[ZMod 2]ZMod 2,e.comp (nativeDel2 X)=P.originalSingularSpinObstruction := by
  let K := actualCollarTruncationCore C b J
  let inc : C(K,X) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨a,ha⟩ :=
    the_actual_original_cut_obstruction_is_a_true_singular_coboundary_after_its_own_relative_two_homology_vanishes_and_all_marked_cut_spheres_are_physically_read
      P C b hb sep J rel p same unit sym pos diff
  obtain ⟨r,_,_,H,_⟩ := actual_spin_finite_original_physical_collars_strongly_retract_to_the_same_marked_core_point
    C b hb sep J
  exact a_closed_native_singular_two_cochain_extends_its_actual_coboundary_along_the_same_original_retract
    inc r H P.originalSingularSpinObstruction
    (P.the_original_singular_spin_obstruction_is_an_actual_mod_two_two_cocycle_on_all_genuine_tetrahedra unit sym pos diff) a ha
end

#print axioms actual_stock_singular_chain_homotopy_reads_the_identical_original_native_two_chain_homotopy
#print axioms the_same_actual_original_cut_and_its_relative_two_group_give_one_singular_coboundary_on_the_entire_unchanged_physical_carrier
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
