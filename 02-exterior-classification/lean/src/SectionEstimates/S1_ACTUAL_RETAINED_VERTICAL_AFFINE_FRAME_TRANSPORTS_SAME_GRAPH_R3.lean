import TOD4_TOD5_S1_ACTUAL_CORNER_LORENTZ_FRAME_PRESERVES_GIVEN_VERTICAL_R2
import Mathlib.Analysis.Calculus.ContDiff.Basic

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any bona fide linear change retaining the original vertical
splits as a positive time dilation, a horizontal shear of time,
and an invertible change of base. Thus all three true graphs
are pushed through the same coordinates and visible branch. -/
theorem actualS1_retained_vertical_affine_frame_keeps_same_weak_graph_and_face_gap
    (A : (ℝ × E) ≃L[ℝ] (ℝ × E)) (k : ℝ) (k0 : 0<k) (AZ : A (1,0)=(k,0)) :
    ∃ (J : E ≃L[ℝ] E) (ℓ : E→L[ℝ]ℝ),
      (∀ (t : ℝ) (x : E),A (t,x)=(k*t+ℓ x,J x)) ∧
      ∀ h f g : E→ℝ,
        let H := fun y=>k*h (J.symm y)+ℓ (J.symm y)
        let F := fun y=>k*f (J.symm y)+ℓ (J.symm y)
        let G := fun y=>k*g (J.symm y)+ℓ (J.symm y)
        (∀ x,A (h x,x)=(H (J x),J x)) ∧
        (∀ y,F y<G y↔f (J.symm y)<g (J.symm y)) ∧
        (DifferentiableAt ℝ h (0:E)→HasFDerivAt H
          ((k • fderiv ℝ h (0:E)+ℓ).comp J.symm.toContinuousLinearMap) (0:E)) := by
  let I : E→L[ℝ](ℝ × E) := (0 : E→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ E)
  let U := A.toContinuousLinearMap.comp I
  let V := A.symm.toContinuousLinearMap.comp I
  let L := (ContinuousLinearMap.fst ℝ ℝ E).comp U
  let R := (ContinuousLinearMap.snd ℝ ℝ E).comp U
  let S := (ContinuousLinearMap.snd ℝ ℝ E).comp V
  have v (t : ℝ) : A (t,0)=(k*t,0) := by
    have e : (t,(0:E))=t • (1,0) := by simp
    rw [e,map_smul,AZ]
    exact Prod.ext (mul_comm t k) (smul_zero _)
  have W (t : ℝ) (x : E) : A (t,x)=(k*t+L x,R x) := by
    have e : (t,x)=(t,(0:E))+((0:ℝ),x) := by simp
    rw [e,map_add,v]
    exact Prod.ext rfl (zero_add _)
  have RS (y : E) : R (S y)=y := by
    have e := A.apply_symm_apply (0,y)
    have q : A.symm (0,y)=((A.symm (0,y)).1,S y) := rfl
    rw [q,W] at e
    exact congrArg Prod.snd e
  have SR (x : E) : S (R x)=x := by
    have w : A (-(L x)/k,x)=(0,R x) := by
      rw [W]
      have e : k*(-(L x)/k)+L x=0 := by field_simp [k0.ne'];ring
      rw [e]
    have Q : A.symm (0,R x)=(-(L x)/k,x) := (A.symm_apply_eq).2 w.symm
    exact congrArg Prod.snd Q
  let J : E ≃L[ℝ] E :=
    { toLinearEquiv :=
        { toLinearMap := R.toLinearMap
          invFun := S
          left_inv := SR
          right_inv := RS }
      continuous_toFun := R.continuous
      continuous_invFun := S.continuous }
  refine ⟨J,L,W,?_⟩
  intro h f g H F G
  refine ⟨?_,?_,?_⟩
  · intro x
    change A (h x,x)=(k*h (J.symm (J x))+L (J.symm (J x)),J x)
    rw [J.symm_apply_apply]
    exact W (h x) x
  · intro y
    change k*f (J.symm y)+L (J.symm y)<k*g (J.symm y)+L (J.symm y)↔_
    exact add_lt_add_iff_right (L (J.symm y)) |>.trans (mul_lt_mul_iff_of_pos_left k0)
  · intro dh
    let K := J.symm.toContinuousLinearMap
    have U : HasFDerivAt (fun x=>k*h x+L x) (k • fderiv ℝ h (0:E)+L) 0 :=
      (dh.hasFDerivAt.const_mul k).add L.hasFDerivAt
    have V : HasFDerivAt (fun x=>k*h x+L x) (k • fderiv ℝ h (0:E)+L) (K 0) := by
      simpa only [map_zero] using U
    exact V.comp 0 K.hasFDerivAt

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_retained_vertical_affine_frame_keeps_same_weak_graph_and_face_gap

