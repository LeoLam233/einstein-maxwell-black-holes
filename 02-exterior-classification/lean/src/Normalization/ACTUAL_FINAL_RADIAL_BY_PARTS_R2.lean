import TOD2_NORM_PLANAR_SQUARES_R4
import TOD2_NORM_RADIAL_FINAL_POSITIVE_R2
import TOD2_NORM_TRANSVERSE_ROTATION_R2

/-! C30R L591–595 on the actual whole plane. The matrix-transposed
radial test operates on the same twist Ω, and the only boundary
term is the original true vanishing exterior flux of fY. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option maxRecDepth 4130
set_option maxHeartbeats 2100000

theorem norm_original_final_radial_transpose_read
    (C : TransverseMatrix) (A V grad L : NormPlane) (D G f : ℝ) :
    let Jv := normTransverseAct normTransverseJ V
    let Y := normTransverseAct C.transpose Jv
    let Ω := D • A+normTransverseAct C (grad-G • A)+f • L
    normDot V (normTransverseAct normTransverseJ.transpose Ω)=
      normDot grad Y+D*normDot Jv A-G*normDot Y A+f*normDot Jv L := by
  simp only [normTransverseAct,normTransverseJ,normPlaneAct,normDot,Matrix.transpose_apply,
    Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem norm_original_final_whole_plane_radial_green
    (f : NormPlane→ℝ) (Y : NormPlane→NormPlane)
    (hf : Differentiable ℝ f) (hy : Differentiable ℝ Y)
    (L : Integrable (fun x=>normDot (normGrad f x) (Y x)))
    (R : Integrable (fun x=>f x*normDiv Y x))
    (δ C : ℝ) (hδ : 0<δ) (hC : 0≤C)
    (tail : let U := fun x=>f x • Y x
      ∀r:ℝ,1≤r→∀u∈Icc (-r) r,
         |(U (r,u)).1|≤C*r^(-1-δ:ℝ) ∧ |(U (-r,u)).1|≤C*r^(-1-δ:ℝ) ∧
         |(U (u,r)).2|≤C*r^(-1-δ:ℝ) ∧ |(U (u,-r)).2|≤C*r^(-1-δ:ℝ)) :
    (∫x,f x*normDiv Y x)= -(∫x,normDot (normGrad f x) (Y x)) := by
  let U := fun x=>f x • Y x
  have cU : Differentiable ℝ U := hf.smul hy
  have eq : normDiv U =fun x=>normDot (normGrad f x) (Y x)+f x*normDiv Y x :=
    funext (fun x=>norm_div_smul (hf x) (hy x))
  have I : Integrable (normDiv U) := eq.symm ▸ L.add R
  have H := killingTail_planar_vanishing_actual_square_flux U cU I δ C hδ hC tail
  rw [eq,integral_add L R] at H
  linarith only [H]

end
end EMClassification
#print axioms EMClassification.norm_original_final_radial_transpose_read
#print axioms EMClassification.norm_original_final_whole_plane_radial_green

