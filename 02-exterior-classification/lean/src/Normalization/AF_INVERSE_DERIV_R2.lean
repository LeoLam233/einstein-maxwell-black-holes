import TOD2_NORM_GAUSS_PULL_R5
import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The first derivative of the original spatial inverse is
the actual differential of h⁻¹ h=I, with its two inverse
factors. The inverse itself obtains smoothness from the same
metric coefficients, not from an independent inverse jet. -/
namespace EMClassification
open Set Filter Function
open scoped Topology BigOperators ContDiff Matrix
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 3400000

theorem norm_actual_matrix_inverse_derivative
    {I : Type*} [Fintype I] [DecidableEq I]
    (A : ℝ→Matrix I I ℝ) (t : ℝ) (dA dB : Matrix I I ℝ)
    (h : ∀i j,HasDerivAt (fun s=>A s i j) (dA i j) t)
    (g : ∀i j,HasDerivAt (fun s=>(A s)⁻¹ i j) (dB i j) t)
    (near : ∀ᶠ s in 𝓝 t,IsUnit (A s).det) :
    dB= -((A t)⁻¹*dA*(A t)⁻¹) := by
  have prod : dA*(A t)⁻¹+A t*dB=0 := by
    ext i j
    have J : HasDerivAt (fun s=>(A s*(A s)⁻¹) i j) ((dA*(A t)⁻¹+A t*dB) i j) t := by
      simp only [Matrix.mul_apply,Matrix.add_apply,←Finset.sum_add_distrib]
      exact HasDerivAt.fun_sum (fun k _=>(h i k).mul (g k j))
    have H : (fun s=>(A s*(A s)⁻¹) i j)=ᶠ[𝓝 t] fun _=>(1:Matrix I I ℝ) i j :=
      near.mono (fun s hs=>congrArg (fun m:Matrix I I ℝ=>m i j) (Matrix.mul_nonsing_inv _ hs))
    exact J.unique ((hasDerivAt_const t ((1:Matrix I I ℝ) i j)).congr_of_eventuallyEq H)
  have q : A t*dB= -(dA*(A t)⁻¹) := eq_neg_of_add_eq_zero_right prod
  calc
    dB = (A t)⁻¹*(A t*dB) := by rw [←mul_assoc,Matrix.nonsing_inv_mul _ near.self_of_nhds,one_mul]
    _ = _ := by rw [q,mul_neg,←mul_assoc]

theorem norm_original_spatial_inverse_directional
    (A : SpatialCov2) (O : Set SpaceModel) (ho : IsOpen O)
    (smooth : ∀i j,ContDiffOn ℝ ∞ (fun s=>A s i j) O)
    (inv : ∀x∈O,IsUnit (A x).det)
    (x v : SpaceModel) (hx : x∈O) :
    (fun i j => fderiv ℝ (fun y=>(A y)⁻¹ i j) x v)=
      -((A x)⁻¹*(show Matrix Ix3 Ix3 ℝ from fun i j=>fderiv ℝ (fun y=>A y i j) x v)*(A x)⁻¹) := by
  let I : ℝ→Matrix Ix3 Ix3 ℝ := A ∘ normCutLine x v
  let dA : Matrix Ix3 Ix3 ℝ := fun i j=>fderiv ℝ (fun y=>A y i j) x v
  let dB : Matrix Ix3 Ix3 ℝ := fun i j=>fderiv ℝ (fun y=>(A y)⁻¹ i j) x v
  have z : normCutLine x v 0=x := by simp [normCutLine]
  have Q : ∀ᶠ s in 𝓝 (0:ℝ),normCutLine x v s∈O := by
    have near : O∈𝓝 (normCutLine x v 0) := by rw [z]; exact ho.mem_nhds hx
    exact (normCutLine_jet x v).continuousAt.eventually near
  have invReg := actualMatrix_inverse_coefficient_contDiffOn O A smooth (fun y hy=>(inv y hy).ne_zero)
  have h (i j : Ix3) : HasDerivAt (fun s=>I s i j) (dA i j) 0 :=
    norm_cut_line_derivative _ (A:=v) (((smooth i j).differentiableOn (by simp) x hx).differentiableAt (ho.mem_nhds hx))
  have g (i j : Ix3) : HasDerivAt (fun s=>(I s)⁻¹ i j) (dB i j) 0 :=
    norm_cut_line_derivative _ (A:=v) (((invReg i j).differentiableOn (by simp) x hx).differentiableAt (ho.mem_nhds hx))
  have M := norm_actual_matrix_inverse_derivative I 0 dA dB h g (Q.mono (fun s hs=>inv _ hs))
  change dB=_
  simpa only [I,Function.comp_apply,z] using M

end
end EMClassification
#print axioms EMClassification.norm_actual_matrix_inverse_derivative
#print axioms EMClassification.norm_original_spatial_inverse_directional
