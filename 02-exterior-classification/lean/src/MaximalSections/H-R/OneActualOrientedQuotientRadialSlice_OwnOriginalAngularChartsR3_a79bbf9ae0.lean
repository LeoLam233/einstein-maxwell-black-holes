import C30RTod5TheTruePositiveAngularChartChangesTransportTheSamePhysicalAreaContractionWithoutASecondFormR2
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Order.IntermediateValue

namespace EMClassification.Tod4
open Set Filter Function
open EMClassification.Tod3.Recovery
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "A₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₃" => ℝ×A₂

private theorem angularJacobianIsNativeLinearDet (J : A₂→L[ℝ]A₂) :
    (c30rTod5NativeAngularJacobian J).det=LinearMap.det J.toLinearMap := by
  let B : Module.Basis (Fin 2) ℝ A₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have readBasis (j : Fin 2) : B j=knActualAngularAxis j := by
    ext l
    simp [B,knActualAngularAxis,EuclideanSpace.single_apply,eq_comm]
  have h : c30rTod5NativeAngularJacobian J=LinearMap.toMatrix B B J.toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply,readBasis]
    simp [c30rTod5NativeAngularJacobian,B]
  rw [h,LinearMap.det_toMatrix]

private theorem one_sign_of_a_true_connected_coordinate_frame
    {U : Set A₂} (conn : IsPreconnected U) (d : A₂→ℝ) (dc : ContinuousOn d U)
    (dn : ∀ z∈U,d z≠0) (z : A₂) (Z : z∈U) :
    let ε : ℝ := if 0<d z then 1 else -1
    (ε=1∨ε= -1) ∧ ∀ x∈U,0<ε*d x := by
  dsimp only
  by_cases p : 0<d z
  · rw [if_pos p]
    refine ⟨Or.inl rfl,?_⟩
    intro x X
    rw [one_mul]
    by_contra! h
    obtain ⟨w,W,dw⟩ := conn.intermediate_value X Z dc
      (show 0∈Icc (d x) (d z) from ⟨h,p.le⟩)
    exact dn w W dw
  · rw [if_neg p]
    have nz : d z<0 := lt_of_le_of_ne (le_of_not_gt p) (dn z Z)
    refine ⟨Or.inr rfl,fun x X=>?_⟩
    have nx : d x<0 := by
      by_contra! h
      obtain ⟨w,W,dw⟩ := conn.intermediate_value Z X dc
        (show 0∈Icc (d z) (d x) from ⟨nz.le,h⟩)
      exact dn w W dw
    linarith only [nx]

/-- On the original physical collar, use one positive radius and the
already oriented receiving charts of the same orbit space. Each original
convex angular room has one sign fixed by its genuine radial-angular
Jacobian. The actual overlap is a block map with radial derivative one.
No artificial transfer to a sphere or re-selection of angles is involved. -/
theorem c30rTod5_the_same_physical_radial_product_and_its_oriented_quotient_readers_determine_compatible_signs_of_all_original_angular_chart_derivatives
    {C Q : Type*} [TopologicalSpace C] [TopologicalSpace Q]
    (r₀ : ℝ) (B : ℝ×C→Q) (e : C→OpenPartialHomeomorph C A₂) (k : C→OpenPartialHomeomorph Q X₃)
    (owns : ∀ i,i∈(e i).source) (connected : ∀ i,IsPreconnected (e i).target)
    (ref : ∀ i z,z∈(e i).target→B (r₀,(e i).symm z)∈(k i).source)
    (BC : ∀ i z,z∈(e i).target→ContinuousAt B (r₀,(e i).symm z))
    (D : C→A₂→(X₃→L[ℝ]X₃))
    (Dwrite : ∀ i z,z∈(e i).target→
      HasFDerivAt (fun w:X₃=>k i (B (w.1,(e i).symm w.2))) (D i z) (r₀,z))
    (Dcont : ∀ i,ContinuousOn (fun z=>LinearMap.det (D i z).toLinearMap) (e i).target)
    (Dne : ∀ i z,z∈(e i).target→LinearMap.det (D i z).toLinearMap≠0)
    (A : C→C→A₂→(A₂→L[ℝ]A₂))
    (ad : ∀ i j z,z∈(e i).target→(e i).symm z∈(e j).source→
      HasFDerivAt (e j ∘ (e i).symm) (A i j z) z)
    (pos : ∀ i j q,q∈(k i).source→q∈(k j).source→
      ∃ P : X₃→L[ℝ]X₃,HasFDerivAt (k j ∘ (k i).symm) P (k i q) ∧ 0<LinearMap.det P.toLinearMap) :
    ∃ ε : C→ℝ,(∀ i,ε i=1∨ε i= -1) ∧
      ∀ i j z,z∈(e i).target→(e i).symm z∈(e j).source→
        0<ε i*(c30rTod5NativeAngularJacobian (A i j z)).det*ε j := by
  let d (i : C) (z : A₂) := LinearMap.det (D i z).toLinearMap
  let ε (i : C) : ℝ := if 0<d i (e i i) then 1 else -1
  have sign (i : C) : (ε i=1∨ε i= -1) ∧ ∀ z∈(e i).target,0<ε i*d i z :=
    one_sign_of_a_true_connected_coordinate_frame (connected i) (d i) (Dcont i) (Dne i) (e i i)
      ((e i).map_source (owns i))
  refine ⟨ε,fun i=>(sign i).1,?_⟩
  intro i j z Z Y
  let w₀ : X₃ := (r₀,z)
  let x := (e i).symm z
  let y := e j x
  have yT : y∈(e j).target := (e j).map_source Y
  have lx : (e j).symm y=x := (e j).left_inv Y
  let q := B (r₀,x)
  have qI : q∈(k i).source := ref i z Z
  have qJ : q∈(k j).source := by
    simpa only [lx] using ref j y yT
  obtain ⟨P,dP,pP⟩ := pos i j q qI qJ
  let J := A i j z
  let G (n : C) (w : X₃) := k n (B (w.1,(e n).symm w.2))
  let K := k j ∘ (k i).symm
  let F : X₃→X₃ := Prod.map id (e j ∘ (e i).symm)
  let L : X₃→L[ℝ]X₃ := (ContinuousLinearMap.id ℝ ℝ).prodMap J
  have dF : HasFDerivAt F L w₀ :=
    HasFDerivAt.prodMap w₀ (hasFDerivAt_id (𝕜:=ℝ) r₀) (ad i j z Z Y)
  have dG₁ : HasFDerivAt (G i) (D i z) w₀ := Dwrite i z Z
  have dG₂ : HasFDerivAt (G j) (D j y) (F w₀) := Dwrite j y yT
  have H : HasFDerivAt (K∘G i) (P.comp (D i z)) w₀ := dP.comp w₀ dG₁
  have V : HasFDerivAt (G j∘F) ((D j y).comp L) w₀ := dG₂.comp w₀ dF
  have pc : ContinuousAt (fun w:X₃=>(e i).symm w.2) w₀ :=
    ((e i).continuousOn_symm.continuousAt ((e i).open_target.mem_nhds Z)).comp
      (f:=Prod.snd) continuous_snd.continuousAt
  have qc : ContinuousAt (fun w:X₃=>B (w.1,(e i).symm w.2)) w₀ :=
    (BC i z Z).comp (f:=fun w:X₃=>(w.1,(e i).symm w.2))
      (continuous_fst.continuousAt.prodMk pc)
  have Eq : K∘G i=ᶠ[𝓝 w₀] G j∘F := by
    filter_upwards [pc.eventually ((e j).open_source.mem_nhds Y),
      qc.eventually ((k i).open_source.mem_nhds qI)] with w U W
    change k j ((k i).symm (k i (B (w.1,(e i).symm w.2)))) =
      k j (B (w.1,(e j).symm (e j ((e i).symm w.2))))
    rw [(k i).left_inv W,(e j).left_inv U]
  have joint : P.comp (D i z)=(D j y).comp L :=
    H.unique (V.congr_of_eventuallyEq Eq)
  have dL : LinearMap.det L.toLinearMap=LinearMap.det J.toLinearMap := by
    change LinearMap.det ((LinearMap.id : ℝ→ₗ[ℝ]ℝ).prodMap J.toLinearMap)=_
    rw [LinearMap.det_prodMap,LinearMap.det_id,one_mul]
  have detEq : LinearMap.det P.toLinearMap*d i z=d j y*LinearMap.det J.toLinearMap := by
    have h := congrArg (fun M : X₃→L[ℝ]X₃=>LinearMap.det M.toLinearMap) joint
    change LinearMap.det (P.toLinearMap.comp (D i z).toLinearMap)=
      LinearMap.det ((D j y).toLinearMap.comp L.toLinearMap) at h
    rw [LinearMap.det_comp,LinearMap.det_comp,dL] at h
    exact h
  have unit (l : C) : ε l*ε l=1 := by
    rcases (sign l).1 with e₀|e₀ <;> rw [e₀] <;> norm_num
  rw [angularJacobianIsNativeLinearDet]
  change 0<ε i*LinearMap.det J.toLinearMap*ε j
  have E : (ε j*d j y)*(ε i*LinearMap.det J.toLinearMap*ε j)=
      LinearMap.det P.toLinearMap*(ε i*d i z) := by
    calc
      _=(ε j*ε j)*ε i*(d j y*LinearMap.det J.toLinearMap) := by ring
      _=_ := by rw [unit j,←detEq];ring
  by_contra! neg
  have t := mul_nonpos_of_nonneg_of_nonpos ((sign j).2 y yT).le neg
  rw [E] at t
  exact (not_le_of_gt (mul_pos pP ((sign i).2 z Z))) t

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_physical_radial_product_and_its_oriented_quotient_readers_determine_compatible_signs_of_all_original_angular_chart_derivatives