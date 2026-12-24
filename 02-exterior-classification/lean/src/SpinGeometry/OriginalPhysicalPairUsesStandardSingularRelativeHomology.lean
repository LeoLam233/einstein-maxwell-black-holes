import C30RSeatSpin.OriginalTruncatedCoreBoundarySphereChainDecomposition
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Topology.Category.TopCat.EpiMono

/-! Comparison of the actual low-degree F₂ chains used at the physical
C30R core with Mathlib's ordinary relative homology of its singular
simplicial pair. The two comparisons preserve every old generator, its
faces, and every included old boundary simplex. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Convexity CategoryTheory Limits Opposite
open scoped Simplicial BigOperators
noncomputable section
set_option autoImplicit false

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private abbrev F₂ := ZMod 2
private abbrev stockCoefficient : ModuleCat.{u} F₂ := ModuleCat.of F₂ (ULift.{u} F₂)
private abbrev setOfSingular (X : Type u) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)

private abbrev stockAbsolute (X : Type u) [TopologicalSpace X] : ChainComplex (ModuleCat.{u} F₂) ℕ :=
  (setOfSingular X).chainComplex stockCoefficient

private def stockSimplexEquiv (n : ℕ) :
    (setOfSingular X) _⦋n⦌ ≃ C(NativeSimplex n,X) :=
  (TopCat.of X).toSSetObjEquiv (op ⦋n⦌)

private def stockIncludeSimplex {n : ℕ} (p : C(NativeSimplex n,X)) :
    stockCoefficient ⟶ (stockAbsolute X).X n :=
  (setOfSingular X).ιChainComplex ((stockSimplexEquiv n).symm p)

private def stockWrite (X : Type u) [TopologicalSpace X] (n : ℕ) :
    NativeChain X n→ₗ[F₂](stockAbsolute X).X n :=
  Finsupp.lsum F₂ (fun p=>LinearMap.toSpanSingleton F₂ ((stockAbsolute X).X n)
    ((stockIncludeSimplex p).hom (ULift.up 1)))

private theorem stockWrite_on_generator {n : ℕ} (p : C(NativeSimplex n,X)) :
    stockWrite X n (nativeGenerator p)=(stockIncludeSimplex p).hom (ULift.up 1) := by
  rw [stockWrite,nativeGenerator,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply_one]

private def stockReadSummand (n : ℕ) (p : setOfSingular X _⦋n⦌) :
    stockCoefficient ⟶ ModuleCat.of F₂ (NativeChain X n) :=
  ModuleCat.ofHom {
    toFun := fun x=>x.down • nativeGenerator (stockSimplexEquiv n p)
    map_add' := by intro a b; exact add_smul a.down b.down _
    map_smul' := by intro a b; exact mul_smul a b.down _ }

private def stockReading (X : Type u) [TopologicalSpace X] (n : ℕ) :
    (stockAbsolute X).X n ⟶ ModuleCat.of F₂ (NativeChain X n) :=
  ((setOfSingular X).isColimitChainComplexXCofan stockCoefficient n).desc
    (Cofan.mk _ (stockReadSummand n))

private theorem stockReading_summand {n : ℕ} (p : setOfSingular X _⦋n⦌) :
    (setOfSingular X).ιChainComplex (R:=stockCoefficient) p ≫ stockReading X n = stockReadSummand n p :=
  ((setOfSingular X).isColimitChainComplexXCofan stockCoefficient n).fac _ ⟨p⟩

private theorem stockReadWrite_unit {n : ℕ} (p : C(NativeSimplex n,X)) :
    (stockReading X n).hom (stockWrite X n (nativeGenerator p))=nativeGenerator p := by
  rw [stockWrite_on_generator]
  have h := congrArg (fun f : stockCoefficient ⟶ ModuleCat.of F₂ (NativeChain X n) =>
    f.hom (ULift.up 1)) (stockReading_summand ((stockSimplexEquiv n).symm p))
  change (stockReading X n).hom ((stockIncludeSimplex p).hom (ULift.up 1))=
    (1:F₂) • nativeGenerator (stockSimplexEquiv n ((stockSimplexEquiv n).symm p)) at h
  simpa only [Equiv.apply_symm_apply,one_smul] using h

private theorem stockReadWrite (n : ℕ) :
    (stockReading X n).hom.comp (stockWrite X n)=LinearMap.id := by
  apply Finsupp.lhom_ext
  intro p a
  have h : Finsupp.single p a=a • nativeGenerator p := by simp [nativeGenerator,Finsupp.smul_single]
  rw [h,map_smul,map_smul,LinearMap.comp_apply,stockReadWrite_unit,LinearMap.id_apply]

private theorem stockWriteRead (n : ℕ) :
    stockReading X n ≫ ModuleCat.ofHom (stockWrite X n)=𝟙 ((stockAbsolute X).X n) := by
  apply SSet.chainComplex_hom_ext
  intro p
  rw [←Category.assoc,stockReading_summand,Category.comp_id]
  ext x
  change stockWrite X n (x.down • nativeGenerator (stockSimplexEquiv n p))=
    ((setOfSingular X).ιChainComplex (R:=stockCoefficient) p).hom x
  rw [map_smul,stockWrite_on_generator]
  change x.down • ((setOfSingular X).ιChainComplex (R:=stockCoefficient)
    ((stockSimplexEquiv n).symm (stockSimplexEquiv n p))).hom (ULift.up 1)=_
  rw [Equiv.symm_apply_apply,← map_smul]
  congr 1
  apply ULift.ext
  change x.down * 1=x.down
  exact mul_one _

def originalOrdinaryChainToMathlib (n : ℕ) :
    NativeChain X n ≃ₗ[F₂] (stockAbsolute X).X n :=
  LinearEquiv.ofLinearMap (stockWrite X n) (stockReading X n).hom
    (by
      have h := congrArg (fun f : (stockAbsolute X).X n ⟶ (stockAbsolute X).X n=>f.hom)
        (stockWriteRead (X:=X) n)
      exact h)
    (stockReadWrite (X:=X) n)

private theorem ordinaryChain_on_generator {n : ℕ} (p : C(NativeSimplex n,X)) :
    originalOrdinaryChainToMathlib n (nativeGenerator p)=(stockIncludeSimplex p).hom (ULift.up 1) :=
  stockWrite_on_generator p

private def stockInclusion (B : Set X) : TopCat.of (Set.Elem B) ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

/-- The genuine topological pair carries its ordinary singular simplicial pair,
not a nerve in which a physical boundary label has been replaced. -/
def originalStockSingularPair (B : Set X) : SSetPair.{u} := by
  letI : Mono (stockInclusion B) :=
    (TopCat.mono_iff_injective (stockInclusion B)).mpr Subtype.val_injective
  exact SSetPair.of (TopCat.toSSet.map (stockInclusion B))

private abbrev stockRel (B : Set X) : ChainComplex (ModuleCat.{u} F₂) ℕ :=
  (originalStockSingularPair B).chainComplex stockCoefficient

private abbrev stockRelπ (B : Set X) (n : ℕ) : (stockAbsolute X).X n ⟶ (stockRel B).X n :=
  ((originalStockSingularPair B).chainComplexπ stockCoefficient).f n

private abbrev stockInc (B : Set X) (n : ℕ) : (stockAbsolute (Set.Elem B)).X n ⟶ (stockAbsolute X).X n :=
  (SSet.chainComplexMap (originalStockSingularPair B).hom stockCoefficient).f n

private theorem stockChainIncl (B : Set X) (n : ℕ) (z : NativeChain (Set.Elem B) n) :
    (stockInc B n).hom (originalOrdinaryChainToMathlib n z)=
      originalOrdinaryChainToMathlib n (nativeSubspacePush B n z) := by
  have h : (stockInc B n).hom.comp (originalOrdinaryChainToMathlib n).toLinearMap=
      (originalOrdinaryChainToMathlib n).toLinearMap.comp (nativeSubspacePush B n) := by
    apply Finsupp.lhom_ext
    intro p a
    have t : Finsupp.single p a=a • nativeGenerator p := by simp [nativeGenerator,Finsupp.smul_single]
    rw [t,map_smul,map_smul]
    congr 1
    change (stockInc B n).hom (originalOrdinaryChainToMathlib n (nativeGenerator p))=
      originalOrdinaryChainToMathlib n (nativeChainPush ⟨Subtype.val,continuous_subtype_val⟩ n (nativeGenerator p))
    rw [nativeChainPush_on_generator,ordinaryChain_on_generator,ordinaryChain_on_generator]
    have G := SSet.ι_chainComplexMap_f (setOfSingular (Set.Elem B)) (setOfSingular X)
      (originalStockSingularPair B).hom stockCoefficient
      ((stockSimplexEquiv n).symm p)
    have hmap : (originalStockSingularPair B).hom.app (op ⦋n⦌) ((stockSimplexEquiv n).symm p)=
        (stockSimplexEquiv n).symm ((⟨Subtype.val,continuous_subtype_val⟩ : C(Set.Elem B,X)).comp p) := by rfl
    have G' := G.trans (congrArg (fun q : setOfSingular X _⦋n⦌=>
      (setOfSingular X).ιChainComplex (R:=stockCoefficient) q) hmap)
    exact congrArg (fun f : stockCoefficient ⟶ (stockAbsolute X).X n=>f.hom (ULift.up 1)) G'
  exact LinearMap.congr_fun h z

private theorem stockFaceIndex {n : ℕ} (p : C(NativeSimplex (n+1),X)) (i : Fin (n+2)) :
    (setOfSingular X).δ i ((stockSimplexEquiv (n+1)).symm p)=
      (stockSimplexEquiv n).symm (p.comp (nativeFace i)) := by
  apply (stockSimplexEquiv n).injective
  rw [Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro z
  rw [ContinuousMap.comp_apply]
  change (stockSimplexEquiv n) ((setOfSingular X).δ i ((stockSimplexEquiv (n+1)).symm p)) z=
    p (StdSimplex.map i.succAbove z)
  rw [show ((stockSimplexEquiv n) ((setOfSingular X).δ i ((stockSimplexEquiv (n+1)).symm p))) z=
    (stockSimplexEquiv (n+1)) ((stockSimplexEquiv (n+1)).symm p) (StdSimplex.map i.succAbove z) from
      TopCat.toSSetObjEquiv_δ_apply _ i z,Equiv.apply_symm_apply]

private theorem alternatingSignIsOne {V : Type*} [AddCommGroup V] [Module F₂ V] (n : ℕ) (v : V) :
    (-1 : ℤ)^n • v=v := by
  rw [← Int.cast_smul_eq_zsmul F₂, Int.cast_pow, Int.cast_neg,Int.cast_one,
    show (-1:F₂)=1 by decide,one_pow,one_smul]

private theorem stockDelGenerator {n : ℕ} (p : C(NativeSimplex (n+1),X)) :
    ((stockAbsolute X).d (n+1) n).hom (originalOrdinaryChainToMathlib (n+1) (nativeGenerator p)) =
      ∑ i : Fin (n+2),originalOrdinaryChainToMathlib n (nativeGenerator (p.comp (nativeFace i))) := by
  rw [ordinaryChain_on_generator]
  have h := SSet.ιChainComplex_d (setOfSingular X) stockCoefficient ((stockSimplexEquiv (n+1)).symm p)
  simp only [stockFaceIndex] at h
  have eq := congrArg (fun f : stockCoefficient ⟶ (stockAbsolute X).X n => f.hom (ULift.up 1)) h
  simpa only [ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_sum,ModuleCat.hom_zsmul,
    LinearMap.sum_apply,alternatingSignIsOne,ordinaryChain_on_generator,stockIncludeSimplex] using eq

private theorem self_add_modtwo_zero {V : Type*} [AddCommGroup V] [Module F₂ V] (v : V) : v+v=0 := by
  calc v+v = ((1:F₂)+1) • v := by rw [add_smul,one_smul]
       _ = 0 := by rw [show (1:F₂)+1=0 by decide,zero_smul]

private theorem stockDel2 (z : NativeChain X 2) :
    ((stockAbsolute X).d 2 1).hom (originalOrdinaryChainToMathlib 2 z)=
      originalOrdinaryChainToMathlib 1 (nativeDel2 X z) := by
  have h : ((stockAbsolute X).d 2 1).hom.comp (originalOrdinaryChainToMathlib 2).toLinearMap=
      (originalOrdinaryChainToMathlib 1).toLinearMap.comp (nativeDel2 X) := by
    apply Finsupp.lhom_ext
    intro p a
    have t : Finsupp.single p a=a • nativeGenerator p := by simp [nativeGenerator,Finsupp.smul_single]
    rw [t,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,stockDelGenerator,nativeDel2_on_pointed_simplex,
      map_add,map_sub]
    rw [Fin.sum_univ_three]
    let v (i : Fin 3) := originalOrdinaryChainToMathlib 1 (nativeGenerator (p.comp (nativeFace i)))
    change v 0+v 1+v 2=v 2+v 0-v 1
    have sign : -(v 1)=v 1 := (neg_eq_iff_add_eq_zero).mpr (self_add_modtwo_zero (v 1))
    rw [sub_eq_add_neg,sign]
    abel
  exact LinearMap.congr_fun h z

private theorem stockDel3 (z : NativeChain X 3) :
    ((stockAbsolute X).d 3 2).hom (originalOrdinaryChainToMathlib 3 z)=
      originalOrdinaryChainToMathlib 2 (nativeDel3 X z) := by
  have h : ((stockAbsolute X).d 3 2).hom.comp (originalOrdinaryChainToMathlib 3).toLinearMap=
      (originalOrdinaryChainToMathlib 2).toLinearMap.comp (nativeDel3 X) := by
    apply Finsupp.lhom_ext
    intro p a
    have t : Finsupp.single p a=a • nativeGenerator p := by simp [nativeGenerator,Finsupp.smul_single]
    rw [t,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,stockDelGenerator,nativeDel3_on_pointed_simplex,
      map_add,map_sub]
    rw [Fin.sum_univ_four]
    let v (i : Fin 4) := originalOrdinaryChainToMathlib 2 (nativeGenerator (p.comp (nativeFace i)))
    change v 0+v 1+v 2+v 3=v 0-v 1+v 2-v 3
    have sign (i : Fin 4) : -(v i)=v i := (neg_eq_iff_add_eq_zero).mpr (self_add_modtwo_zero (v i))
    simp only [sub_eq_add_neg,sign]
  exact LinearMap.congr_fun h z

private theorem stockRelative_exact_inclusion_quotient (B : Set X) (n : ℕ) :
    (stockInc B n).hom.range=(stockRelπ B n).hom.ker := by
  let P := originalStockSingularPair B
  let T := ShortComplex.mk (stockInc B n) (stockRelπ B n) (P.chainComplex_condition_f stockCoefficient n)
  have ex : T.Exact := T.exact_of_g_is_cokernel (P.isColimitCokernelCoforkChainComplexX stockCoefficient n)
  exact (T.moduleCat_exact_iff_range_eq_ker).mp ex

private def stockRelativeWrite (B : Set X) (n : ℕ) :
    NativeRelativeChain B n→ₗ[F₂](stockRel B).X n :=
  (nativeSubspacePush B n).range.liftQ
    ((stockRelπ B n).hom.comp (originalOrdinaryChainToMathlib n).toLinearMap) (by
      rintro _ ⟨v,rfl⟩
      change (stockRelπ B n).hom (originalOrdinaryChainToMathlib n (nativeSubspacePush B n v))=0
      rw [←stockChainIncl B n]
      apply LinearMap.mem_ker.mp
      rw [←stockRelative_exact_inclusion_quotient]
      exact LinearMap.mem_range_self _ _)

private theorem stockRelativeWrite_on_mkQ (B : Set X) (n : ℕ) (v : NativeChain X n) :
    stockRelativeWrite B n ((nativeSubspacePush B n).range.mkQ v)=
      (stockRelπ B n).hom (originalOrdinaryChainToMathlib n v) := rfl

def originalRelativeChainToMathlib (B : Set X) (n : ℕ) :
    NativeRelativeChain B n ≃ₗ[F₂] (stockRel B).X n :=
  LinearEquiv.ofBijective (stockRelativeWrite B n) (by
    constructor
    · apply (LinearMap.ker_eq_bot.mp ?_)
      rw [Submodule.eq_bot_iff]
      intro z hz
      obtain ⟨v,rfl⟩ := (nativeSubspacePush B n).range.mkQ_surjective z
      have h : originalOrdinaryChainToMathlib n v∈(stockInc B n).hom.range := by
        rw [stockRelative_exact_inclusion_quotient]
        exact hz
      obtain ⟨y,hy⟩ := h
      obtain ⟨u,rfl⟩ := (originalOrdinaryChainToMathlib (X:=Set.Elem B) n).surjective y
      have e : nativeSubspacePush B n u=v := by
        apply (originalOrdinaryChainToMathlib n).injective
        exact (stockChainIncl B n u).symm.trans hy
      apply LinearMap.mem_ker.mp
      rw [Submodule.ker_mkQ]
      exact ⟨u,e⟩
    · intro z
      have : Epi (stockRelπ B n) :=
        Cofork.IsColimit.epi ((originalStockSingularPair B).isColimitCokernelCoforkChainComplexX stockCoefficient n)
      have sur := (ModuleCat.epi_iff_surjective (stockRelπ B n)).mp inferInstance
      obtain ⟨y,rfl⟩ := sur z
      obtain ⟨v,rfl⟩ := (originalOrdinaryChainToMathlib (X:=X) n).surjective y
      exact ⟨(nativeSubspacePush B n).range.mkQ v,rfl⟩)

private theorem relativeStandardDel2 (B : Set X) (v : NativeRelativeChain B 2) :
    ((stockRel B).d 2 1).hom (originalRelativeChainToMathlib B 2 v)=
      originalRelativeChainToMathlib B 1 (nativeRelativeDel2 B v) := by
  obtain ⟨z,rfl⟩ := (nativeSubspacePush B 2).range.mkQ_surjective v
  change ((stockRel B).d 2 1).hom ((stockRelπ B 2).hom (originalOrdinaryChainToMathlib 2 z))=
    (stockRelπ B 1).hom (originalOrdinaryChainToMathlib 1 (nativeDel2 X z))
  rw [←stockDel2]
  have h := ((originalStockSingularPair B).chainComplexπ stockCoefficient).comm 2 1
  have eq := congrArg (fun f : (stockAbsolute X).X 2 ⟶ (stockRel B).X 1=>f.hom) h
  change ((stockRel B).d 2 1).hom.comp (stockRelπ B 2).hom=
    (stockRelπ B 1).hom.comp ((stockAbsolute X).d 2 1).hom at eq
  exact LinearMap.congr_fun eq (originalOrdinaryChainToMathlib 2 z)

private theorem relativeStandardDel3 (B : Set X) (v : NativeRelativeChain B 3) :
    ((stockRel B).d 3 2).hom (originalRelativeChainToMathlib B 3 v)=
      originalRelativeChainToMathlib B 2 (nativeRelativeDel3 B v) := by
  obtain ⟨z,rfl⟩ := (nativeSubspacePush B 3).range.mkQ_surjective v
  change ((stockRel B).d 3 2).hom ((stockRelπ B 3).hom (originalOrdinaryChainToMathlib 3 z))=
    (stockRelπ B 2).hom (originalOrdinaryChainToMathlib 2 (nativeDel3 X z))
  rw [←stockDel3]
  have h := ((originalStockSingularPair B).chainComplexπ stockCoefficient).comm 3 2
  have eq := congrArg (fun f : (stockAbsolute X).X 3 ⟶ (stockRel B).X 2=>f.hom) h
  change ((stockRel B).d 3 2).hom.comp (stockRelπ B 3).hom=
    (stockRelπ B 2).hom.comp ((stockAbsolute X).d 3 2).hom at eq
  exact LinearMap.congr_fun eq (originalOrdinaryChainToMathlib 3 z)

/-- Actual stock relative H₂ vanishing on the same singular pair has
precisely the concrete exactness consumed by the physical sphere argument. -/
theorem original_native_relative_two_exact_of_original_stock_singular_homology_zero (B : Set X)
    (h : IsZero ((stockRel B).homology 2)) :
    (nativeRelativeDel2 B).ker≤(nativeRelativeDel3 B).range := by
  have hE : (stockRel B).ExactAt 2 := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr h
  have hS : ((stockRel B).sc' 3 2 1).Exact := (HomologicalComplex.exactAt_iff' (stockRel B) 3 2 1
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 3 2 from rfl))
    ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl))).mp hE
  have hR : ((stockRel B).d 3 2).hom.range=((stockRel B).d 2 1).hom.ker :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp hS
  intro v hv
  have mem : originalRelativeChainToMathlib B 2 v∈((stockRel B).d 3 2).hom.range := by
    rw [hR]
    change ((stockRel B).d 2 1).hom (originalRelativeChainToMathlib B 2 v)=0
    rw [relativeStandardDel2]
    have hh : nativeRelativeDel2 B v=0 := hv
    rw [hh,map_zero]
  obtain ⟨w,wh⟩ := mem
  obtain ⟨z,rfl⟩ := (originalRelativeChainToMathlib B 3).surjective w
  exact ⟨z,(originalRelativeChainToMathlib B 2).injective ((relativeStandardDel3 B z).symm.trans wh)⟩


/-- The degree-two ordinary Mathlib relative singular homology of a named
subspace in its actual ambient type, with precisely the mod-two coefficients. -/
abbrev originalRelativeSingularH2 (B : Set X) : ModuleCat.{u} F₂ :=
  (stockRel B).homology 2

/-- The exact C30R boundary-generation conclusion when the standard
relative group of this same original compact pair vanishes. -/
theorem same_original_physical_spheres_generate_all_old_two_cycles_from_its_standard_relative_group
    {A : Type u} {I : Type*} [TopologicalSpace A] [T2Space X] [CompactSpace A]
    (C : I→ActualTopologicalProductCollar X A) (b : I→ℝ) (hb : ∀ i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) (J : Finset I) :
    let K := actualCollarTruncationCore C b J
    let B := nativeActualCoreBoundary C b J
    IsZero (originalRelativeSingularH2 B) →
      ∀ z : NativeChain K 2,nativeDel2 K z=0→
        ∃ (v : J→NativeChain A 2) (w : NativeChain K 3), (∀ i,nativeDel2 A (v i)=0) ∧
          z=(∑ i : J,nativeSubspacePush B 2
            (nativeChainPush (nativeCoreSphereInclusion C b hb sep J i) 2 (v i)))+nativeDel3 K w := by
  classical
  intro K B h z hz
  have ex := original_native_relative_two_exact_of_original_stock_singular_homology_zero B h
  obtain ⟨q,hq,w,hw⟩ := native_boundary_cycles_cover_absolute_two_classes_of_the_same_pair B ex z hz
  obtain ⟨v,hv,hqv⟩ := the_real_boundary_two_cycle_is_the_sum_of_true_cycles_in_each_of_its_own_original_cut_spheres
    C b hb sep J q hq
  exact ⟨v,w,hv,by rw [hw,hqv,map_sum]⟩

#print axioms same_original_physical_spheres_generate_all_old_two_cycles_from_its_standard_relative_group
#print axioms originalOrdinaryChainToMathlib
#print axioms originalRelativeChainToMathlib
#print axioms original_native_relative_two_exact_of_original_stock_singular_homology_zero
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
