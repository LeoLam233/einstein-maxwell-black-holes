import C30RTod5TheActualSmoothBarrierContactHasNonpositiveHessianInEveryOriginalComparisonDirection
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Vd" => V→L[ℝ]ℝ

/-- At actual upper contact of two height functions on the same original
stationary chart, their gradients coincide. Thus the base dependence of the
true flux cancels exactly in the divergence difference. In the same positive
graph symbol's coframe the remaining term is the nonpositive trace of the
actual difference Hessian. No uniform ellipticity between distant graphs is
needed in this strict barrier test. -/
theorem c30rTod5_the_actual_stationary_flux_divergence_orders_one_strict_upper_barrier_at_every_true_contact
    {I J : Type*} [Fintype I] [Fintype J]
    (axis : I→V) (slot : I→V→ₗ[ℝ]ℝ)
    (frame : ∀ x : V,(∑ i,slot i x • axis i)=x)
    (u b : V→ℝ) (q : V) (top : IsLocalMax (fun x=>u x-b x) q)
    (uD : ∀ᶠ x in 𝓝 q,DifferentiableAt ℝ u x)
    (bD : ∀ᶠ x in 𝓝 q,DifferentiableAt ℝ b x)
    (Hu Hb : V→L[ℝ]Vd)
    (U : HasFDerivAt (fderiv ℝ u) Hu q) (B : HasFDerivAt (fderiv ℝ b) Hb q)
    (A : V×Vd→V) (K : V×Vd→L[ℝ]V)
    (D : HasFDerivAt A K (q,fderiv ℝ u q))
    (w : J→V) (fac : ∀ ξ : Vd,K ((0:V),ξ)=∑ j,ξ (w j) • w j) :
    let left := fun x=>A (x,fderiv ℝ u x)
    let right := fun x=>A (x,fderiv ℝ b x)
    (∑ i,slot i (fderiv ℝ left q (axis i)))≤∑ i,slot i (fderiv ℝ right q (axis i)) := by
  intro F L
  let v := fun x=>u x-b x
  let H := Hu-Hb
  have Vd₀ : ∀ᶠ x in 𝓝 q,DifferentiableAt ℝ v x := by
    filter_upwards [uD,bD] with x U B
    exact U.sub B
  have Vr : fderiv ℝ v=ᶠ[𝓝 q] (fderiv ℝ u-fderiv ℝ b) := by
    filter_upwards [uD,bD] with x U B
    exact fderiv_sub U B
  have V₂ : HasFDerivAt (fderiv ℝ v) H q := (U.sub B).congr_of_eventuallyEq Vr
  obtain ⟨dv,hess⟩ :=
    c30rTod5_a_genuine_upper_graph_contact_has_nonpositive_same_height_hessian_in_every_original_direction
      v q top Vd₀ H V₂
  have first' : fderiv ℝ u q-fderiv ℝ b q=0 := by
    rw [← fderiv_sub uD.self_of_nhds bD.self_of_nhds]
    exact dv
  have first : fderiv ℝ u q=fderiv ℝ b q := sub_eq_zero.mp first'
  let idV := ContinuousLinearMap.id ℝ V
  have Ud : HasFDerivAt (fun x=> (x,fderiv ℝ u x)) (idV.prod Hu) q :=
    idV.hasFDerivAt.prodMk U
  have Bd : HasFDerivAt (fun x=> (x,fderiv ℝ b x)) (idV.prod Hb) q :=
    idV.hasFDerivAt.prodMk B
  have Fd : fderiv ℝ F q=K.comp (idV.prod Hu) := (D.comp q Ud).fderiv
  have ADb : HasFDerivAt A K (q,fderiv ℝ b q) := by rwa [first] at D
  have Ld : fderiv ℝ L q=K.comp (idV.prod Hb) := (ADb.comp q Bd).fderiv
  have diff (i : I) : fderiv ℝ F q (axis i)-fderiv ℝ L q (axis i)=K (0,H (axis i)) := by
    rw [Fd,Ld]
    change K (axis i,Hu (axis i))-K (axis i,Hb (axis i))=K (0,H (axis i))
    rw [←map_sub]
    have e : (axis i,Hu (axis i))-(axis i,Hb (axis i))=(0,H (axis i)) := by
      apply Prod.ext
      · exact sub_self _
      · rfl
    rw [e]
  have rows (i : I) :
      slot i (fderiv ℝ F q (axis i))-slot i (fderiv ℝ L q (axis i))=
        ∑ j,H (axis i) (w j)*slot i (w j) := by
    rw [←map_sub,diff,fac]
    simp only [map_sum,map_smul,smul_eq_mul]
  have diag (j : J) :
      (∑ i,H (axis i) (w j)*slot i (w j))=H (w j) (w j) := by
    have hh := congrArg (fun x : V=>H x (w j)) (frame (w j))
    simpa only [map_sum,ContinuousLinearMap.sum_apply,map_smul,ContinuousLinearMap.smul_apply,
      smul_eq_mul,mul_comm] using hh
  apply sub_nonpos.mp
  rw [←Finset.sum_sub_distrib]
  simp_rw [rows]
  rw [Finset.sum_comm]
  simp_rw [diag]
  exact Finset.sum_nonpos (fun j _=>hess (w j))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_stationary_flux_divergence_orders_one_strict_upper_barrier_at_every_true_contact
