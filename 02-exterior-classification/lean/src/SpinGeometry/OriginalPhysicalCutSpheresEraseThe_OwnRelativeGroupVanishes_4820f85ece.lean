import C30RSeatSpin.OriginalPhysicalSingularObstructionIsClosedAndExactOnItsOwnFramedSubspaces
import C30RSeatSpin.OriginalPhysicalPairUsesStandardSingularRelativeHomology

/-! Same-cut singular obstruction criterion. The true original
orientation and measured metric are unchanged. Each original spherical
cut is its literal parameterization at its own collar height. A single
registered actual chart containing that sphere supplies its original
physical frame. The only homological input is vanishing of the **same**
stock mod-two relative degree-two group, not a comparison to a
surrogate core or a guessed finite triangulation. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function CategoryTheory Limits Tod4 PairedGeometry RestHarmonic SpinObstruction
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

universe u v
variable {M X : Type u} [TopologicalSpace M] [TopologicalSpace X]
variable {A : ActualSpatialMetricAtlas M} {o : RestActualSpatialClosedOrientedTwo A}
variable (P : ActualOriginalPhysicalSingularSpinChoices A o)

theorem actual_native_singular_chain_push_preserves_the_identical_continuous_composition
    {Y : Type v} [TopologicalSpace Y] (f : C(X,M)) (g : C(Y,X)) (n : ℕ) :
    nativeChainPush (f.comp g) n=(nativeChainPush f n).comp (nativeChainPush g n) := by
  apply Finsupp.lhom_ext
  intro s r
  have q : Finsupp.single s r=r • nativeGenerator s := by simp [nativeGenerator,Finsupp.smul_single]
  rw [q,map_smul,map_smul]
  congr 1
  simp only [LinearMap.comp_apply,nativeChainPush_on_generator,ContinuousMap.comp_assoc]

theorem the_entire_true_original_chart_makes_the_registered_singular_obstruction_exact_on_every_parameterized_physical_subspace
    (f : C(X,M)) (p : M) (inside : ∀x,f x∈(A.chart p).source)
    (unit : ∀ q x,x∈(A.chart q).target → o.sign q x*o.sign q x=1)
    (sym : ∀ q x,x∈(A.chart q).target→∀ i j,A.metric q x i j=A.metric q x j i)
    (pos : ∀ q x,x∈(A.chart q).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric q x) w)
    (diff : ∀ q r,ContDiffOn ℝ ∞ (A.transition q r)
      ((A.chart q).target∩(A.chart q).symm ⁻¹' (A.chart r).source)) :
    ∃ a : NativeChain X 1 →ₗ[ZMod 2] ZMod 2,
      P.originalSingularSpinObstruction.comp (nativeChainPush f 2)=a.comp (nativeDel2 X) := by
  let B (q : M) (x : X) := A.signedSpinRotation o p q (A.chart p (f x))
  have c (q : M) : ContinuousOn (B q) (f ⁻¹' (A.chart q).source) := by
    apply (A.signed_spin_rotation_continuous_on_its_actual_pair_of_spatial_chart_sources o unit sym pos diff p q).comp
      f.continuous.continuousOn
    exact fun x hx=>⟨inside x,hx⟩
  have h (q : M) (x : X) (hx : f x∈(A.chart q).source) :
      (B q x).transpose*B q x=1 ∧ (B q x).det=1 :=
    let z := A.signed_spin_rotation_is_actual_unit_and_reverse_on_the_same_physical_overlap o unit sym pos (inside x) hx
    ⟨z.1,z.2.1⟩
  have g (q r : M) (x : X) (hq : f x∈(A.chart q).source) (hr : f x∈(A.chart r).source) :
      B r x=A.signedSpinRotation o q r (A.chart q (f x))*B q x :=
    (A.signed_spin_rotation_has_actual_three_chart_composition o unit sym pos (inside x) hq hr).symm
  obtain ⟨a,aa⟩ := P.a_genuine_continuous_framed_map_into_the_same_actual_physical_atlas_pays_its_native_singular_obstruction_by_one_original_edge_cochain
    f B c (fun q x hx=>(h q x hx).1) (fun q x hx=>(h q x hx).2) g unit sym pos
  refine ⟨a,?_⟩
  apply Finsupp.lhom_ext
  intro s r
  have q : Finsupp.single s r=r • nativeGenerator s := by simp [nativeGenerator,Finsupp.smul_single]
  rw [q,map_smul,map_smul]
  congr 1
  simp only [LinearMap.comp_apply,nativeChainPush_on_generator,aa]

section
variable {Y : Type u} {I : Type v} [TopologicalSpace Y] [T2Space M] [CompactSpace Y]
variable (C : I→ActualTopologicalProductCollar M Y) (b : I→ℝ)
variable (hb : ∀i,(C i).lower<b i)
variable (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set M) ((C j).U : Set M)))
variable (J : Finset I)

local notation "K" => actualCollarTruncationCore C b J
local notation "B" => nativeActualCoreBoundary C b J

def actualOriginalCutSphereInItsUnchangedPhysicalCarrier (i : J) : C(Y,M) :=
  let inc : C(K,M) := ⟨Subtype.val,continuous_subtype_val⟩
  let j : C(B,K) := ⟨Subtype.val,continuous_subtype_val⟩
  inc.comp (j.comp (nativeCoreSphereInclusion C b hb sep J i))

theorem the_original_cut_sphere_uses_exactly_its_own_old_original_point_without_replacing_the_physical_section
    (i : J) (y : Y) :
    actualOriginalCutSphereInItsUnchangedPhysicalCarrier C b hb sep J i y=
      ((C i.val).coordinates.symm (y,⟨b i.val,hb i.val⟩)).val := rfl

theorem the_actual_original_cut_obstruction_is_a_true_singular_coboundary_after_its_own_relative_two_homology_vanishes_and_all_marked_cut_spheres_are_physically_read
    (rel : IsZero (originalRelativeSingularH2 B))
    (p : J→M)
    (sameCut : ∀i y,actualOriginalCutSphereInItsUnchangedPhysicalCarrier C b hb sep J i y∈
      (A.chart (p i)).source)
    (unit : ∀ q x,x∈(A.chart q).target → o.sign q x*o.sign q x=1)
    (sym : ∀ q x,x∈(A.chart q).target→∀ i j,A.metric q x i j=A.metric q x j i)
    (pos : ∀ q x,x∈(A.chart q).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric q x) w)
    (diff : ∀ q r,ContDiffOn ℝ ∞ (A.transition q r)
      ((A.chart q).target∩(A.chart q).symm ⁻¹' (A.chart r).source)) :
    let inc : C(K,M) := ⟨Subtype.val,continuous_subtype_val⟩
    ∃ e : NativeChain K 1→ₗ[ZMod 2]ZMod 2,
      e.comp (nativeDel2 K)=P.originalSingularSpinObstruction.comp (nativeChainPush inc 2) := by
  classical
  intro inc
  let j : C(B,K) := ⟨Subtype.val,continuous_subtype_val⟩
  let q : NativeChain K 2→ₗ[ZMod 2]ZMod 2 :=
    P.originalSingularSpinObstruction.comp (nativeChainPush inc 2)
  have closed (z : NativeChain K 3) : q (nativeDel3 K z)=0 := by
    change P.originalSingularSpinObstruction (nativeChainPush inc 2 (nativeDel3 K z))=0
    rw [←nativeDel3_push]
    exact P.the_original_singular_spin_obstruction_is_an_actual_mod_two_two_cocycle_on_all_genuine_tetrahedra
      unit sym pos diff _
  have sphere (i : J) (z : NativeChain Y 2) (hz : nativeDel2 Y z=0) :
      q (nativeSubspacePush B 2 (nativeChainPush (nativeCoreSphereInclusion C b hb sep J i) 2 z))=0 := by
    let h := nativeCoreSphereInclusion C b hb sep J i
    let f := actualOriginalCutSphereInItsUnchangedPhysicalCarrier C b hb sep J i
    obtain ⟨a,eq⟩ := the_entire_true_original_chart_makes_the_registered_singular_obstruction_exact_on_every_parameterized_physical_subspace
      P f (p i) (sameCut i) unit sym pos diff
    have fused : nativeChainPush f 2 z=nativeChainPush inc 2
        (nativeSubspacePush B 2 (nativeChainPush h 2 z)) := by
      change nativeChainPush (inc.comp (j.comp h)) 2 z=nativeChainPush inc 2
        (nativeChainPush j 2 (nativeChainPush h 2 z))
      rw [actual_native_singular_chain_push_preserves_the_identical_continuous_composition inc (j.comp h) 2,
        actual_native_singular_chain_push_preserves_the_identical_continuous_composition j h 2]
      rfl
    change P.originalSingularSpinObstruction (nativeChainPush inc 2
      (nativeSubspacePush B 2 (nativeChainPush h 2 z)))=0
    rw [←fused,←LinearMap.comp_apply,eq,LinearMap.comp_apply,hz,map_zero]
  exact the_original_boundary_pair_kills_any_native_closed_obstruction_once_its_actual_cut_spheres_do
    C b hb sep J (original_native_relative_two_exact_of_original_stock_singular_homology_zero B rel)
    q closed sphere

end

#print axioms the_entire_true_original_chart_makes_the_registered_singular_obstruction_exact_on_every_parameterized_physical_subspace
#print axioms the_actual_original_cut_obstruction_is_a_true_singular_coboundary_after_its_own_relative_two_homology_vanishes_and_all_marked_cut_spheres_are_physically_read
end
end EMClassification.Tod3.SpinClifford
