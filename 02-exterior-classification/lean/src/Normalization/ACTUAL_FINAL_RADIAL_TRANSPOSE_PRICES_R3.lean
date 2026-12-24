import TOD2_NORM_ACTUAL_RADIAL_TEST_WORD_PRICE_R3
import TOD2_NORM_TRANSVERSE_RADIAL_DIVERGENCE_ERROR_R3
import TOD2_NORM_ACTUAL_FINAL_RADIAL_BY_PARTS_R2

/-! Use the same C that expresses the physical twist.
Its transpose in the final Stokes integral has divergence
equal to the exact positive radial test plus the controlled
original C-J error. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4700
set_option maxHeartbeats 4500000

def normActualStokesTranspose (C:NormPlane→TransverseMatrix) (V:NormPlane→NormPlane) (x:NormPlane) : NormPlane :=
  normTransverseAct ((C x)ᵀ*normTransverseJ) (V x)

theorem norm_actual_planar_matrix_bundle_C1
    (C:NormPlane→TransverseMatrix) (V:NormPlane→NormPlane)
    (C1:∀i j,ContDiff ℝ 1 (fun x=>C x i j)) (V1:ContDiff ℝ 1 V) :
    ContDiff ℝ 1 (fun x=>normTransverseAct (C x) (V x)) := by
  exact (((C1 0 0).mul V1.fst).add ((C1 0 1).mul V1.snd)).prodMk
    (((C1 1 0).mul V1.fst).add ((C1 1 1).mul V1.snd))

theorem norm_actual_planar_matrix_bundle_size
    (C:TransverseMatrix) (w:NormPlane) (K:ℝ) (k:0≤K)
    (price:∀i j,|C i j|≤K) : ‖normTransverseAct C w‖≤2*K*‖w‖ := by
  have p : |w.1|≤‖w‖ := by rw [Prod.norm_def,←Real.norm_eq_abs];exact le_max_left _ _
  have q : |w.2|≤‖w‖ := by rw [Prod.norm_def,←Real.norm_eq_abs];exact le_max_right _ _
  have h (i:Fin 2) : |C i 0*w.1+C i 1*w.2|≤2*K*‖w‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul (price i 0) p (abs_nonneg _) k)
      (mul_le_mul (price i 1) q (abs_nonneg _) k)).trans_eq (by ring)
  rw [normTransverseAct,normPlaneAct,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (h 0) (h 1)

theorem norm_actual_stokes_div_transposed_paid
    (C:NormPlane→TransverseMatrix) (V:NormPlane→NormPlane)
    (Z δ K B:ℝ) (z0:0<Z) (k0:0≤K) (b0:0≤B)
    (Cr:∀i j,ContDiff ℝ 1 (fun x=>C x i j)) (Vr:ContDiff ℝ 1 V)
    (Vvalue:∀x,‖V x‖≤(normTransverseRadius Z x)⁻¹)
    (Vword:∀x,‖fderiv ℝ V x‖≤9*((normTransverseRadius Z x)^2)⁻¹)
    (Vdiv:∀x,normDiv V x=δ*Z^δ*normTransverseWeight Z δ x)
    (CV:∀x i j,|C x i j|≤B)
    (E0:∀x i j,|C x i j-normTransverseJ i j|≤K*(normTransverseRadius Z x)^(-δ:ℝ))
    (E1:∀x i j k,|fderiv ℝ (fun y=>C y i j) x (normPlanarBasis k)|≤
      K*(normTransverseRadius Z x)^(-1-δ:ℝ)) :
    let Y := normActualStokesTranspose C V
    let J := fun x=>normTransverseAct normTransverseJ (V x)
    ContDiff ℝ 1 Y ∧ Continuous (normDiv Y) ∧
    (∀x,‖J x‖≤1/normTransverseRadius Z x ∧ ‖Y x‖≤(2*B)/normTransverseRadius Z x) ∧
    ∀x,|normDiv Y x-δ*Z^δ*normTransverseWeight Z δ x|≤40*K*normTransverseWeight Z δ x := by
  intro Y J
  let E := fun x=>(C x-normTransverseJ)ᵀ*normTransverseJ
  let A := fun x=>normTransverseAct (E x) (V x)
  have J1 : ContDiff ℝ 1 J := norm_actual_planar_matrix_bundle_C1 _ V (fun _ _=>contDiff_const) Vr
  have Yform : Y=fun x=>normTransverseAct (C x)ᵀ (J x) := by
    funext x
    exact norm_transverse_act_mul _ _ _
  have Y1 : ContDiff ℝ 1 Y := by
    rw [Yform]
    exact norm_actual_planar_matrix_bundle_C1 _ J (fun i j=>Cr j i) J1
  have Jm (x:NormPlane) : ‖J x‖=‖V x‖ := by
    unfold J normTransverseAct normPlaneAct
    simp [normTransverseJ,Prod.norm_def,max_comm]
  have Ybound (x:NormPlane) : ‖Y x‖≤(2*B)/normTransverseRadius Z x := by
    have a := norm_actual_planar_matrix_bundle_size ((C x)ᵀ) (J x) B b0 (fun i j=>CV x j i)
    rw [Yform]
    exact a.trans ((mul_le_mul_of_nonneg_left ((Jm x).trans_le (Vvalue x)) (by positivity)).trans_eq
      (by rw [div_eq_mul_inv]))
  have Erow (i j:Fin 2) :
      (fun x=>E x i j)=
        (if j=0 then fun x=>C x 1 i-normTransverseJ 1 i
          else fun x=> -(C x 0 i-normTransverseJ 0 i)) := by
    funext x
    fin_cases j <;> simp [E,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply, normTransverseJ]
  have Ereg (i j:Fin 2) : ContDiff ℝ 1 (fun x=>E x i j) := by
    rw [Erow]
    split
    · exact (Cr 1 i).sub contDiff_const
    · exact ((Cr 0 i).sub contDiff_const).neg
  have Eprice (x:NormPlane) (i j:Fin 2) :
      |E x i j|≤K*(normTransverseRadius Z x)^(-δ:ℝ) := by
    have q := congrFun (Erow i j) x
    rw [q]
    split
    · exact E0 x 1 i
    · simpa only [abs_neg] using E0 x 0 i
  have Edprice (x:NormPlane) (i j:Fin 2) :
      |fderiv ℝ (fun y=>E y i j) x (normPlanarBasis i)|≤
        K*(normTransverseRadius Z x)^(-1-δ:ℝ) := by
    have dz (a:ℝ) : fderiv ℝ (fun _ : NormPlane=>a) x=0 := (hasFDerivAt_const a x).fderiv
    rw [Erow]
    split
    · rw [fderiv_fun_sub ((Cr 1 i).differentiable (by decide) x) (differentiableAt_const _)]
      simpa only [dz,_root_.sub_apply,_root_.zero_apply,sub_zero] using E1 x 1 i i
    · rw [fderiv_fun_neg, fderiv_fun_sub ((Cr 0 i).differentiable (by decide) x) (differentiableAt_const _)]
      simpa only [dz,_root_.sub_apply,_root_.zero_apply,sub_zero,_root_.neg_apply,abs_neg] using E1 x 0 i i
  have Jnorm : normTransverseJᵀ*normTransverseJ=(1:TransverseMatrix) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [normTransverseJ,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,Matrix.one_apply]
  have Eadd (x:NormPlane) : (C x)ᵀ*normTransverseJ=1+E x := by
    unfold E
    rw [Matrix.transpose_sub,Matrix.sub_mul,Jnorm]
    abel
  have Yadd : Y=fun x=>V x+A x := by
    funext x
    unfold Y normActualStokesTranspose A
    rw [Eadd]
    apply Prod.ext <;> simp only [normTransverseAct,normPlaneAct,Matrix.add_apply,Prod.fst_add,Prod.snd_add]
    · change ((1:TransverseMatrix) 0 0+E x 0 0)*(V x).1+((1:TransverseMatrix) 0 1+E x 0 1)*(V x).2=_
      norm_num [Matrix.one_apply]; ring
    · change ((1:TransverseMatrix) 1 0+E x 1 0)*(V x).1+((1:TransverseMatrix) 1 1+E x 1 1)*(V x).2=_
      norm_num [Matrix.one_apply]; ring
  have A1 : ContDiff ℝ 1 A := norm_actual_planar_matrix_bundle_C1 E V Ereg Vr
  have Ydiff (x:NormPlane) : normDiv Y x=normDiv V x+normDiv A x := by
    unfold normDiv
    rw [Yadd,fderiv_fun_add (Vr.differentiable (by decide) x) (A1.differentiable (by decide) x)]
    simp only [_root_.add_apply,Prod.fst_add,Prod.snd_add]
    ring
  have cDy : Continuous (normDiv Y) := by
    unfold normDiv
    have q := (Y1.fderiv_right (m:=0) (by decide)).continuous
    exact (q.clm_apply continuous_const).fst.add (q.clm_apply continuous_const).snd
  refine ⟨Y1,cDy,fun x=>⟨by rw [Jm,one_div];exact Vvalue x,Ybound x⟩,fun x=>?_⟩
  rw [Ydiff,Vdiv,add_sub_cancel_left]
  exact norm_planar_vector_act_matrix_error_price E V x
    (fun i j=>(Ereg i j).differentiable (by decide) x) (Vr.differentiable (by decide) x)
    (normTransverseRadius Z x) δ K (norm_transverse_physical_radius_pos Z z0 x) k0
    (Eprice x) (Edprice x) (Vvalue x) (Vword x)

end
end EMClassification
#print axioms EMClassification.norm_actual_planar_matrix_bundle_C1
#print axioms EMClassification.norm_actual_planar_matrix_bundle_size
#print axioms EMClassification.norm_actual_stokes_div_transposed_paid
