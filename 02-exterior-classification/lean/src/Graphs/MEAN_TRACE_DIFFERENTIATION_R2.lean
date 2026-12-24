import TOD2_NORM_AF_INVERSE_DERIV_R2
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The loss of one copy of |k|² in the mean-curvature variation is
the derivative of the *same* induced inverse metric. The variation
does not differentiate a trace using a frozen inverse. -/
namespace EMClassification.Tod4
open Set Filter
open scoped BigOperators Topology ContDiff Matrix
noncomputable section

abbrev GraphSpatialMatrix := Matrix Ix3 Ix3 ℝ

def graphMeanTrace (h K : ℝ → GraphSpatialMatrix) (t : ℝ) : ℝ :=
  ((h t)⁻¹ * K t).trace

theorem graphTrace_product_derivative (A B : ℝ → GraphSpatialMatrix)
    (t : ℝ) (dA dB : GraphSpatialMatrix)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (dA i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => B s i j) (dB i j) t) :
    HasDerivAt (fun s => (A s*B s).trace) (dA*B t+A t*dB).trace t := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.add_apply,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (u:=(Finset.univ : Finset Ix3))
    (fun i _ => HasDerivAt.fun_sum (u:=(Finset.univ : Finset Ix3)) (fun j _ =>
      (hA i j).mul (hB j i)))

theorem graphTrace_same_inverse_variation
    (h K : ℝ → GraphSpatialMatrix) (U : Set ℝ) (hU : IsOpen U) (t L : ℝ) (ht : t ∈ U)
    (hReg : ∀ i j, ContDiffOn ℝ ∞ (fun s => h s i j) U)
    (hInv : ∀ s ∈ U, IsUnit (h s).det) (dK : GraphSpatialMatrix)
    (hdh : ∀ i j, HasDerivAt (fun s => h s i j) (2*L*K t i j) t)
    (hdK : ∀ i j, HasDerivAt (fun s => K s i j) (dK i j) t) :
    let Q := (h t)⁻¹
    HasDerivAt (graphMeanTrace h K)
      ((Q*dK).trace - 2*L*((Q*K t)*(Q*K t)).trace) t := by
  let Q := (h t)⁻¹
  let dA : GraphSpatialMatrix := (2*L) • K t
  let dB : GraphSpatialMatrix := fun i j => deriv (fun s => (h s)⁻¹ i j) t
  have hA (i j : Ix3) : HasDerivAt (fun s => h s i j) (dA i j) t := hdh i j
  have hB (i j : Ix3) : HasDerivAt (fun s => (h s)⁻¹ i j) (dB i j) t := by
    have hC := actualMatrix_inverse_coefficient_contDiffOn U h hReg (fun s hs=> (hInv s hs).ne_zero) i j
    exact ((hC.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hIU : ∀ᶠ s in 𝓝 t, IsUnit (h s).det := by
    filter_upwards [hU.mem_nhds ht] with s hs
    exact hInv s hs
  have hdB : dB = -(Q*dA*Q) :=
    norm_actual_matrix_inverse_derivative h t dA dB hA hB hIU
  have hD := graphTrace_product_derivative (fun s => (h s)⁻¹) K t dB dK hB hdK
  change HasDerivAt (graphMeanTrace h K) (dB*K t+Q*dK).trace t at hD
  have hVal : (dB*K t+Q*dK).trace =
      (Q*dK).trace - 2*L*((Q*K t)*(Q*K t)).trace := by
    rw [hdB]
    simp only [dA,Matrix.mul_smul,Matrix.smul_mul,neg_mul,Matrix.trace_add,
      Matrix.trace_neg,Matrix.trace_smul,smul_eq_mul,mul_assoc]
    ring
  change HasDerivAt (graphMeanTrace h K) ((Q*dK).trace - 2*L*((Q*K t)*(Q*K t)).trace) t
  rw [← hVal]
  exact hD

theorem graphTrace_jacobi_contraction
    (h K : ℝ → GraphSpatialMatrix) (U : Set ℝ) (hU : IsOpen U) (t L lap Ric : ℝ) (ht : t ∈ U)
    (hReg : ∀ i j, ContDiffOn ℝ ∞ (fun s => h s i j) U)
    (hInv : ∀ s ∈ U, IsUnit (h s).det) (dK : GraphSpatialMatrix)
    (hdh : ∀ i j, HasDerivAt (fun s => h s i j) (2*L*K t i j) t)
    (hdK : ∀ i j, HasDerivAt (fun s => K s i j) (dK i j) t)
    (hKtrace : ((h t)⁻¹*dK).trace =
      lap + L * ((((h t)⁻¹*K t)*((h t)⁻¹*K t)).trace-Ric))
    (maximal : ∀ᶠ s in 𝓝 t, graphMeanTrace h K s = 0) :
    lap = L * ((((h t)⁻¹*K t)*((h t)⁻¹*K t)).trace+Ric) := by
  have hD := graphTrace_same_inverse_variation h K U hU t L ht hReg hInv dK hdh hdK
  have hz : HasDerivAt (graphMeanTrace h K) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq maximal
  have hc := hD.unique hz
  rw [hKtrace] at hc
  linarith only [hc]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphTrace_product_derivative
#print axioms EMClassification.Tod4.graphTrace_same_inverse_variation
#print axioms EMClassification.Tod4.graphTrace_jacobi_contraction
