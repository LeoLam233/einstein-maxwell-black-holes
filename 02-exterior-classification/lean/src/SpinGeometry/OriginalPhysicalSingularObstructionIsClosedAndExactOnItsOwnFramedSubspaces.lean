import C30RSeatSpin.OriginalPhysicalSingularTriangleChargeIsIndependentOfItsPhysicalFrame

/-! The first actual singular obstruction of the same original physical
oriented frame bundle. A genuinely framed continuous map into that atlas
pays the obstruction on its **ordinary** singular two-chains by an
ordinary one-cochain. In particular the genuine tetrahedral frame gives
the cocycle identity on the exact standard tetrahedral boundary.
A physical boundary sphere may be supplied as a genuinely framed map;
no global trivialization of the original stationary slice is used here. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Convexity Tod4 PairedGeometry RestHarmonic
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
variable {A : ActualSpatialMetricAtlas M} {o : RestActualSpatialClosedOrientedTwo A}

structure ActualOriginalPhysicalSingularSpinChoices
    (A : ActualSpatialMetricAtlas M) (o : RestActualSpatialClosedOrientedTwo A) where
  E : ∀ e : C(NativeSimplex 1,M),ActualOriginalPhysicalSingularEdgeFrame A o e
  G : ∀ s : C(NativeSimplex 2,M),ActualOriginalPhysicalSingularTriangleGauge s E

theorem actual_original_complete_physical_atlas_supplies_its_genuine_singular_edge_and_triangle_choices
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v)
    (diff : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q)
      ((A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source)) :
    Nonempty (ActualOriginalPhysicalSingularSpinChoices A o) := by
  let E (e : C(NativeSimplex 1,M)) := Classical.choice
    (actual_each_true_singular_edge_has_its_physical_frame_and_original_endpoint_lifts e unit sym pos diff)
  let G (s : C(NativeSimplex 2,M)) := Classical.choice
    (actual_each_original_singular_triangle_has_one_physical_gauge_over_its_same_three_true_edges
      (s:=s) E unit sym pos diff)
  exact ⟨⟨E,G⟩⟩

namespace ActualOriginalPhysicalSingularSpinChoices
variable (P : ActualOriginalPhysicalSingularSpinChoices A o)

def originalSingularSpinObstruction : NativeChain M 2 →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.lsum (ZMod 2) (fun s=>LinearMap.toSpanSingleton (ZMod 2) _ (P.G s).originalTriangleCharge)

@[simp] theorem originalSingularSpinObstruction_generator (s : C(NativeSimplex 2,M)) :
    P.originalSingularSpinObstruction (nativeGenerator s)=(P.G s).originalTriangleCharge := by
  rw [originalSingularSpinObstruction,nativeGenerator,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply_one]

theorem a_genuine_continuous_framed_map_into_the_same_actual_physical_atlas_pays_its_native_singular_obstruction_by_one_original_edge_cochain
    (f : C(X,M)) (B : M→X→SpinRealMatrix)
    (c : ∀p,ContinuousOn (B p) (f ⁻¹' (A.chart p).source))
    (ortho : ∀p x,f x∈(A.chart p).source→(B p x).transpose*B p x=1)
    (det : ∀p x,f x∈(A.chart p).source→(B p x).det=1)
    (glue : ∀p q x,f x∈(A.chart p).source→f x∈(A.chart q).source→
      B q x=A.signedSpinRotation o p q (A.chart p (f x))*B p x)
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v) :
    ∃ a : NativeChain X 1 →ₗ[ZMod 2] ZMod 2,∀s : C(NativeSimplex 2,X),
      P.originalSingularSpinObstruction (nativeGenerator (f.comp s))=a (nativeDel2 X (nativeGenerator s)) := by
  classical
  let F (k : ℕ) (s : C(NativeSimplex k,X)) : ActualNativeSingularSimplexPhysicalFrame A o (f.comp s) := {
    mat := fun p x=>B p (s x)
    continuous := fun p=>(c p).comp s.continuous.continuousOn fun _ hx=>hx
    orthogonal := fun p x hx=>ortho p (s x) hx
    positive_det := fun p x hx=>det p (s x) hx
    same_frame := fun p q x hp hq=>glue p q (s x) hp hq }
  have vEx (x : X) : ∃ q,nativeSpinQNorm q=1 ∧ nativeSpinQMatrix q=B (f x) x :=
    one_actual_oriented_physical_rotation_has_a_unit_quaternion _
      (ortho (f x) x (A.memSource _)) (det (f x) x (A.memSource _))
  choose V hV using vEx
  have eEx (e : C(NativeSimplex 1,X)) :
      ∃ L : C(NativeSimplex 1,NativeSpinQuaternion),
        (∀x,nativeSpinQNorm (L x)=1) ∧
        ∀x p,f (e x)∈(A.chart p).source→nativeSpinQMatrix (L x)=
          (B p (e x)).transpose*(P.E (f.comp e)).F.mat p x := by
    obtain ⟨R,r,_⟩ := every_two_original_physical_frames_of_one_genuine_singular_simplex_have_one_continuous_native_comparison_rotation
      A o (F 1 e) (P.E (f.comp e)).F unit sym pos
    obtain ⟨L,h⟩ := actual_any_genuine_singular_comparison_rotation_has_a_continuous_unit_quaternion_lift R r.1
    exact ⟨L,fun x=>(h x).1,fun x p hp=>(h x).2.trans (r.2 p x hp)⟩
  choose Q hQ using eEx
  let eps (e : C(NativeSimplex 1,X)) (j : Fin 2) : ZMod 2 :=
    actualNativeRelativeSpinSign
      (nativeSpinQProduct (V (e (originalSingularPhysicalVertex 1 j)))
        (Q e (originalSingularPhysicalVertex 1 j)))
      ((P.E (f.comp e)).V.q j)
  let a : NativeChain X 1 →ₗ[ZMod 2] ZMod 2 :=
    Finsupp.lsum (ZMod 2) (fun e=>LinearMap.toSpanSingleton (ZMod 2) _ (eps e 0+eps e 1))
  have readA (e : C(NativeSimplex 1,X)) : a (nativeGenerator e)=eps e 0+eps e 1 := by
    dsimp only [a]
    rw [nativeGenerator,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply_one]
  refine ⟨a,fun s=>?_⟩
  let T : ActualOriginalPhysicalSingularTriangleGauge (f.comp s) P.E := {
    F := F 2 s
    V := ⟨fun j=>V (s (originalSingularPhysicalVertex 2 j)),fun j=>(hV _).1,fun j=>(hV _).2⟩
    L := fun i=>Q (s.comp (singularTriangleFace i))
    norm := fun i=> (hQ (s.comp (singularTriangleFace i))).1
    matrix := fun i x p hx=>(hQ (s.comp (singularTriangleFace i))).2 x p hx }
  have read (i : Fin 3) (j : Fin 2) :
      T.originalEndpointCharge i j=eps (s.comp (singularTriangleFace i)) j := by
    change actualNativeRelativeSpinSign
      (nativeSpinQProduct (V (s (originalSingularPhysicalVertex 2 (i.succAbove j))))
        (Q (s.comp (singularTriangleFace i)) (originalSingularPhysicalVertex 1 j)))
      ((P.E (f.comp (s.comp (singularTriangleFace i)))).V.q j) =
        actualNativeRelativeSpinSign
          (nativeSpinQProduct (V (s (singularTriangleFace i (originalSingularPhysicalVertex 1 j))))
            (Q (s.comp (singularTriangleFace i)) (originalSingularPhysicalVertex 1 j)))
          ((P.E (f.comp (s.comp (singularTriangleFace i)))).V.q j)
    rw [original_native_triangle_face_preserves_its_two_numbered_physical_vertices]
  rw [originalSingularSpinObstruction_generator,
    (P.G (f.comp s)).on_one_genuine_singular_triangle_a_change_of_the_original_physical_frame_or_any_of_its_vertex_lifts_does_not_change_the_total_native_charge
      T unit sym pos,ActualOriginalPhysicalSingularTriangleGauge.originalTriangleCharge,
    nativeDel2_on_pointed_simplex,map_sub,map_add,readA,readA,readA]
  simp only [Fin.sum_univ_three,read,sub_eq_add_neg]
  have h : ∀ z : ZMod 2,-z=z := by decide
  simp only [h]
  ac_rfl

theorem the_original_singular_spin_obstruction_is_an_actual_mod_two_two_cocycle_on_all_genuine_tetrahedra
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v)
    (diff : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q)
      ((A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source))
    (z : NativeChain M 3) :
    P.originalSingularSpinObstruction (nativeDel3 M z)=0 := by
  have h : P.originalSingularSpinObstruction.comp (nativeDel3 M)=0 := by
    apply Finsupp.lhom_ext
    intro s r
    have w : Finsupp.single s r=r • nativeGenerator s := by simp [nativeGenerator,Finsupp.smul_single]
    rw [w,map_smul,map_smul]
    suffices hh : P.originalSingularSpinObstruction (nativeDel3 M (nativeGenerator s))=0 by
      simp only [LinearMap.comp_apply,LinearMap.zero_apply,hh,smul_zero]
    obtain ⟨F⟩ := one_genuine_singular_simplex_has_a_physical_oriented_frame_of_the_original_atlas_on_its_entire_image
      A o s unit sym pos diff
    obtain ⟨a,ha⟩ := P.a_genuine_continuous_framed_map_into_the_same_actual_physical_atlas_pays_its_native_singular_obstruction_by_one_original_edge_cochain
      s F.mat F.continuous F.orthogonal F.positive_det F.same_frame unit sym pos
    have v := congrArg a (nativeDel2_del3 (nativeGenerator (ContinuousMap.id (NativeSimplex 3))))
    rw [map_zero,nativeDel3_on_pointed_simplex,map_sub,map_add,map_sub,map_sub,map_add,map_sub] at v
    rw [nativeDel3_on_pointed_simplex,map_sub,map_add,map_sub,ha,ha,ha,ha]
    have id (i : Fin 4) : (ContinuousMap.id (NativeSimplex 3)).comp (nativeFace i)=nativeFace i := rfl
    simpa only [id] using v
  exact DFunLike.congr_fun h z

end ActualOriginalPhysicalSingularSpinChoices

#print axioms ActualOriginalPhysicalSingularSpinChoices.a_genuine_continuous_framed_map_into_the_same_actual_physical_atlas_pays_its_native_singular_obstruction_by_one_original_edge_cochain
#print axioms ActualOriginalPhysicalSingularSpinChoices.the_original_singular_spin_obstruction_is_an_actual_mod_two_two_cocycle_on_all_genuine_tetrahedra
end
end EMClassification.Tod3.SpinClifford
