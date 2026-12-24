import C30RSeatSpin.OriginalPhysicalSingularVerticesFillPreciselyAtZeroTotalInTheirTrueConnectedRoom
import C30RSeatSpin.OriginalPhysicalSingularCochainRespectsTheOriginalCollarDeformation

/-! The true low-degree prism for a continuous physical homotopy.
The same two actual triangles already used for the original
first cohomology keep their marked endpoint and diagonal faces.
This transfers first cycle representatives along real homotopy
equivalences without assuming a nerve comparison. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity unitInterval
open scoped Topology
noncomputable section
set_option autoImplicit false

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

open Lean in
macro "oldPhysicalPathParameter%" last:ident : term => do
  let mod := Name.num `_private.C30RSeatSpin.OriginalTruncatedCoreModTwoSingularFirstCohomology 0
  let ns := `EMClassification.Tod3.SpinObstruction.C30RSeatSpin
  pure (mkCIdent (mod ++ ns ++ last.getId))

private theorem oldPhysicalLineOriginalZero :
    (oldPhysicalPathParameter% simplexLine) 0=StdSimplex.single (0 : Fin 2) := by
  have h := (oldPhysicalPathParameter% line_parameter) (StdSimplex.single (0 : Fin 2))
  have e : (oldPhysicalPathParameter% segmentParameter) (StdSimplex.single (0 : Fin 2))=0 := by
    apply Subtype.ext
    change (StdSimplex.single (R:=ℝ) (0 : Fin 2)).weights 1=0
    simp [StdSimplex.single]
  rw [e] at h
  exact h

private theorem oldPhysicalLineOriginalOne :
    (oldPhysicalPathParameter% simplexLine) 1=StdSimplex.single (1 : Fin 2) := by
  have h := (oldPhysicalPathParameter% line_parameter) (StdSimplex.single (1 : Fin 2))
  have e : (oldPhysicalPathParameter% segmentParameter) (StdSimplex.single (1 : Fin 2))=1 := by
    apply Subtype.ext
    change (StdSimplex.single (R:=ℝ) (1 : Fin 2)).weights 1=1
    simp [StdSimplex.single]
  rw [e] at h
  exact h

private def originalActualVertexTrace {f g : C(X,Y)} (H : f.Homotopy g) (x : X) : C(NativeSimplex 1,Y) :=
  H.toContinuousMap.comp ⟨fun t=>((oldPhysicalPathParameter% segmentParameter) t,x),
    originalOneSimplexTime.continuous.prodMk continuous_const⟩

private def originalActualEdgePrismT₀ {f g : C(X,Y)} (H : f.Homotopy g)
    (s : C(NativeSimplex 1,X)) : C(NativeSimplex 2,Y) :=
  H.toContinuousMap.comp ⟨fun t=>((oldPhysicalPathParameter% upper) t,
    s ((oldPhysicalPathParameter% simplexLine) ((oldPhysicalPathParameter% lower) t))),
    (oldPhysicalPathParameter% upper_continuous).prodMk
      (s.continuous.comp ((oldPhysicalPathParameter% simplexLine_continuous).comp (oldPhysicalPathParameter% lower_continuous)))⟩

private def originalActualEdgePrismT₁ {f g : C(X,Y)} (H : f.Homotopy g)
    (s : C(NativeSimplex 1,X)) : C(NativeSimplex 2,Y) :=
  H.toContinuousMap.comp ⟨fun t=>((oldPhysicalPathParameter% lower) t,
    s ((oldPhysicalPathParameter% simplexLine) ((oldPhysicalPathParameter% upper) t))),
    (oldPhysicalPathParameter% lower_continuous).prodMk
      (s.continuous.comp ((oldPhysicalPathParameter% simplexLine_continuous).comp (oldPhysicalPathParameter% upper_continuous)))⟩

private theorem originalActualTwoPrismTriangles_keep_all_real_endpoint_and_diagonal_faces
    {f g : C(X,Y)} (H : f.Homotopy g) (s : C(NativeSimplex 1,X)) :
    let T₀ := originalActualEdgePrismT₀ H s
    let T₁ := originalActualEdgePrismT₁ H s
    T₀.comp (singularTriangleFace 2)=originalActualVertexTrace H (s (StdSimplex.single 0)) ∧
    T₀.comp (singularTriangleFace 0)=g.comp s ∧
    T₁.comp (singularTriangleFace 2)=f.comp s ∧
    T₁.comp (singularTriangleFace 0)=originalActualVertexTrace H (s (StdSimplex.single 1)) ∧
    T₀.comp (singularTriangleFace 1)=T₁.comp (singularTriangleFace 1) := by
  intro T₀ T₁
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply ContinuousMap.ext <;> intro t
  · change H ((oldPhysicalPathParameter% upper) (singularTriangleFace 2 t),
      s ((oldPhysicalPathParameter% simplexLine) ((oldPhysicalPathParameter% lower) (singularTriangleFace 2 t))))=_
    rw [((oldPhysicalPathParameter% upper_face) t).1,((oldPhysicalPathParameter% lower_face) t).1,oldPhysicalLineOriginalZero]
    rfl
  · change H ((oldPhysicalPathParameter% upper) (singularTriangleFace 0 t),
      s ((oldPhysicalPathParameter% simplexLine) ((oldPhysicalPathParameter% lower) (singularTriangleFace 0 t))))=_
    rw [((oldPhysicalPathParameter% upper_face) t).2.1,((oldPhysicalPathParameter% lower_face) t).2.1,(oldPhysicalPathParameter% line_parameter)]
    exact H.map_one_left _
  · change H ((oldPhysicalPathParameter% lower) (singularTriangleFace 2 t),
      s ((oldPhysicalPathParameter% simplexLine) ((oldPhysicalPathParameter% upper) (singularTriangleFace 2 t))))=_
    rw [((oldPhysicalPathParameter% lower_face) t).1,((oldPhysicalPathParameter% upper_face) t).1,(oldPhysicalPathParameter% line_parameter)]
    exact H.map_zero_left _
  · change H ((oldPhysicalPathParameter% lower) (singularTriangleFace 0 t),
      s ((oldPhysicalPathParameter% simplexLine) ((oldPhysicalPathParameter% upper) (singularTriangleFace 0 t))))=_
    rw [((oldPhysicalPathParameter% lower_face) t).2.1,((oldPhysicalPathParameter% upper_face) t).2.1,oldPhysicalLineOriginalOne]
    rfl
  · change H ((oldPhysicalPathParameter% upper) (singularTriangleFace 1 t),
      s ((oldPhysicalPathParameter% simplexLine) ((oldPhysicalPathParameter% lower) (singularTriangleFace 1 t))))=
      H ((oldPhysicalPathParameter% lower) (singularTriangleFace 1 t),
      s ((oldPhysicalPathParameter% simplexLine) ((oldPhysicalPathParameter% upper) (singularTriangleFace 1 t))))
    rw [((oldPhysicalPathParameter% lower_face) t).2.2,((oldPhysicalPathParameter% upper_face) t).2.2]

def originalActualVertexPrism {f g : C(X,Y)} (H : f.Homotopy g) : NativeVertices X→ₗ[ZMod 2]NativeChain Y 1 :=
  Finsupp.lsum (ZMod 2) (fun x=>LinearMap.toSpanSingleton (ZMod 2) _ (nativeGenerator (originalActualVertexTrace H x)))

@[simp] theorem originalActualVertexPrism_reads_one_point {f g : C(X,Y)} (H : f.Homotopy g) (x : X) :
    originalActualVertexPrism H (Finsupp.single x 1)=nativeGenerator (originalActualVertexTrace H x) := by
  rw [originalActualVertexPrism,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply_one]

def originalActualOneChainPrism {f g : C(X,Y)} (H : f.Homotopy g) : NativeChain X 1→ₗ[ZMod 2]NativeChain Y 2 :=
  Finsupp.lsum (ZMod 2) (fun s=>LinearMap.toSpanSingleton (ZMod 2) _
    (nativeGenerator (originalActualEdgePrismT₀ H s)+nativeGenerator (originalActualEdgePrismT₁ H s)))

@[simp] theorem originalActualOneChainPrism_reads_one_edge {f g : C(X,Y)} (H : f.Homotopy g) (s : C(NativeSimplex 1,X)) :
    originalActualOneChainPrism H (nativeGenerator s)=nativeGenerator (originalActualEdgePrismT₀ H s)+
      nativeGenerator (originalActualEdgePrismT₁ H s) := by
  rw [originalActualOneChainPrism,nativeGenerator,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply_one]

theorem the_genuine_original_degree_one_prism_compares_its_two_actual_endpoint_pushes
    {f g : C(X,Y)} (H : f.Homotopy g) (z : NativeChain X 1) :
    nativeDel2 Y (originalActualOneChainPrism H z)=nativeChainPush f 1 z+nativeChainPush g 1 z+
      originalActualVertexPrism H (nativeDel1 X z) := by
  have Q : (nativeDel2 Y).comp (originalActualOneChainPrism H)=nativeChainPush f 1+nativeChainPush g 1+
      (originalActualVertexPrism H).comp (nativeDel1 X) := by
    apply Finsupp.lhom_ext
    intro s r
    have repr : Finsupp.single s r=r • nativeGenerator s := by simp [nativeGenerator,Finsupp.smul_single]
    rw [repr,map_smul,map_smul]
    congr 1
    obtain ⟨a,b,c,d,e⟩:=originalActualTwoPrismTriangles_keep_all_real_endpoint_and_diagonal_faces H s
    simp only [LinearMap.comp_apply,LinearMap.add_apply,originalActualOneChainPrism_reads_one_edge,
      nativeChainPush_on_generator,map_add,map_sub,nativeDel2_on_pointed_simplex,
      nativeDel1_on_pointed_simplex,originalActualVertexPrism_reads_one_point,a,b,c,d,e]
    have modtwo (w : NativeChain Y 1) : -w=w := by
      ext p
      change -(w p)=w p
      exact (show ∀t : ZMod 2,-t=t by decide) (w p)
    have twice (w : NativeChain Y 1) : w+w=0 := by
      ext p
      change w p+w p=0
      exact (show ∀t : ZMod 2,t+t=0 by decide) (w p)
    simp only [sub_eq_add_neg,modtwo]
    let main := nativeGenerator (f.comp s)+nativeGenerator (g.comp s)+
      (nativeGenerator (originalActualVertexTrace H (s (StdSimplex.single 1)))+
        nativeGenerator (originalActualVertexTrace H (s (StdSimplex.single 0))))
    let diag := nativeGenerator ((originalActualEdgePrismT₁ H s).comp (singularTriangleFace 1))
    calc
      _=(diag+diag)+main := by dsimp only [diag,main]; ac_rfl
      _=_ := by rw [twice,zero_add]
  exact LinearMap.congr_fun Q z

#print axioms the_genuine_original_degree_one_prism_compares_its_two_actual_endpoint_pushes
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
