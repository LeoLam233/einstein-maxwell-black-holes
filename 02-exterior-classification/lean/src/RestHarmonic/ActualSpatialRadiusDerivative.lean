import TOD4_SCHAUDER_NEWTON_ACTUAL_HESSIAN_R5
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Actual far radius on a physical spatial chart. The derivative
is its ordinary Euclidean radial derivative with magnitude at
most the true Cartesian tangent speed. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Tod4
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem rest_mass_actual_spatial_radius_deriv_at_nonzero
    (x : ℝ→SpaceModel) (t : ℝ) (u : SpaceModel)
    (dx : HasDerivAt x u t) (hx : x t≠0) :
    ∃ d : ℝ,HasDerivAt (fun s=>‖x s‖) d t ∧ |d|≤‖u‖ := by
  let P := graphNewtonQ
  let q := ∑ i : Ix3,x t i*u i
  have x0 : 0<‖x t‖ := norm_pos_iff.mpr hx
  have q0 : 0<P (x t) := by
    unfold P
    rw [graphNewtonQ_norm]
    exact sq_pos_of_pos x0
  have DP : DifferentiableAt ℝ P (x t) := by
    unfold P graphNewtonQ
    exact DifferentiableAt.fun_sum (fun i _=>(PiLp.proj 2 (fun _ : Ix3=>ℝ) i).differentiableAt.pow 2)
  have H := DP.hasFDerivAt.comp_hasDerivAt_of_eq t dx rfl
  have K : HasDerivAt (P ∘ x) (2*q) t := by
    rw [←actualGraphNewtonQ_first (x t) u]
    exact H
  have R := (Real.hasDerivAt_sqrt q0.ne').comp t K
  have S (y : SpaceModel) : Real.sqrt (P y)=‖y‖ := by
    change Real.sqrt (graphNewtonQ y)=‖y‖
    rw [graphNewtonQ_norm,Real.sqrt_sq (norm_nonneg _)]
  have C : (Real.sqrt ∘ P ∘ x)=(fun s=>‖x s‖) := funext (fun s=>S (x s))
  have Q : (1/(2*Real.sqrt (P (x t))))*(2*q)=q/‖x t‖ := by
    rw [S]
    field_simp [x0.ne']
  change HasDerivAt (Real.sqrt ∘ P ∘ x) ((1/(2*Real.sqrt (P (x t))))*(2*q)) t at R
  rw [C,Q] at R
  refine ⟨_,R,?_⟩
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ix3)
    (fun i=>x t i) (fun i=>u i)
  change q^2≤graphNewtonQ (x t)*graphNewtonQ u at cs
  rw [graphNewtonQ_norm,graphNewtonQ_norm,←mul_pow,←sq_abs q] at cs
  have cq := (sq_le_sq₀ (abs_nonneg q) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp cs
  rw [abs_div,abs_of_pos x0]
  exact (div_le_iff₀ x0).mpr (by simpa only [mul_comm] using cq)

#print axioms rest_mass_actual_spatial_radius_deriv_at_nonzero
end
end EMClassification.Tod3.RestHarmonic
