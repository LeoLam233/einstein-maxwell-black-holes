import TOD2_NORM_ACTUAL_PLANAR_C_MULTIPLIER_COEFFICIENTS_R3
import TOD2_NORM_ACTUAL_D_MULTIPLIER_SAME_PLANE_FLUX_TAIL_R2
import TOD2_NORM_TRANSVERSE_FIELD_SQUARE_INTEGRABILITY_R4
import TOD2_NORM_PHYSICAL_PLANE_FINITE_ENERGY_R2

/-! Close the D-multiplier from one concrete row C and
the same two real functions D,G. Square-integrability,
flux at infinity and continuity of the multiplier
divergence are consequences of the same row data. -/
namespace EMClassification
open Set Function Filter Matrix MeasureTheory
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option maxRecDepth 4820
set_option maxHeartbeats 4800000

theorem norm_transverseAct_same_planar_product (C:TransverseMatrix) (x:NormPlane) :
    normTransverseAct C x=normPlaneAct (C 0 0) (C 0 1) (C 1 0) (C 1 1) x := by
  rfl

theorem norm_actual_multiplier_D_energy_from_rows
    (D G:NormPlane→ℝ) (C:NormPlane→TransverseMatrix) (rem:NormPlane→NormPlane)
    (Z δ K:ℝ) (z1:1≤Z) (d0:0<δ) (k1:1≤K)
    (hD:ContDiff ℝ 1 D) (hG:ContDiff ℝ 1 G)
    (hC:∀i j,ContDiff ℝ 1 (fun x=>C x i j))
    (sq:∀x,C x*C x=-(normActualPlanarSquareFactor C x) • (1:TransverseMatrix))
    (mix:∀x,normGrad D x=normTransverseAct (C x) (normGrad G x)+rem x)
    (Dprice:∀x,|D x|≤K*(normTransverseRadius Z x)^(-1-δ:ℝ))
    (Gprice:∀x,|G x|≤K*(normTransverseRadius Z x)^(-1-δ:ℝ))
    (C0:∀x i j,|C x i j|≤K)
    (C1:∀x i j k,|fderiv ℝ (fun y=>C y i j) x (normPlanarBasis k)|≤K/normTransverseRadius Z x)
    (hrem:Integrable (fun x=>(normTransverseRadius Z x*‖rem x‖)^2))
    (crem:Continuous rem) :
    let H := fun y=>normTransverseRadius Z y*‖rem y‖
    let C₀ := 12*K^2+8*K+1
    normPhysicalPlaneL2 D ≤
      Real.sqrt (C₀+3*C₀^2)*normPhysicalPlaneL2 G+Real.sqrt 12*normPhysicalPlaneL2 H := by
  intro H C₀
  have z0 : 0<Z := zero_lt_one.trans_le z1
  have k0 : 0≤K := zero_le_one.trans k1
  have c0 : 0≤C₀ := by dsimp [C₀];positivity
  have r (x:NormPlane) : 0<normTransverseRadius Z x := norm_transverse_physical_radius_pos Z z0 x
  let c := normActualPlanarSquareFactor C
  let X := fun x=>normTransverseAct (C x)ᵀ x
  let V := fun x:NormPlane=>(D x^2-c x*G x^2) • x-(2*D x*G x) • X x
  have Cvalue (i j:Fin 2) (x:NormPlane) : DifferentiableAt ℝ (fun y=>C y i j) x :=
    (hC i j).differentiable (by decide) x
  have X1 : ContDiff ℝ 1 X := by
    have a (i j:Fin 2) : ContDiff ℝ 1 (fun x:NormPlane=>(C x)ᵀ i j) := hC j i
    have g (i:Fin 2) : ContDiff ℝ 1
        (fun x:NormPlane=>(C x)ᵀ i 0*x.1+(C x)ᵀ i 1*x.2) :=
      ((a i 0).mul contDiff_fst).add ((a i 1).mul contDiff_snd)
    have e : X=fun x:NormPlane=>(((C x)ᵀ 0 0)*x.1+((C x)ᵀ 0 1)*x.2,
        ((C x)ᵀ 1 0)*x.1+((C x)ᵀ 1 1)*x.2) := by
      funext x
      rfl
    rw [e]
    exact (g 0).prodMk (g 1)
  have c1 : ContDiff ℝ 1 c := by
    unfold c normActualPlanarSquareFactor
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    exact (((hC 0 0).mul (hC 0 0)).add ((hC 0 1).mul (hC 1 0))).neg
  have V1 : ContDiff ℝ 1 V := by
    exact (((hD.pow 2).sub (c1.mul (hG.pow 2))).smul contDiff_id).sub
      ((((contDiff_const (c:=(2:ℝ))).mul hD).mul hG).smul X1)
  have divc : Continuous (normDiv V) := by
    unfold normDiv
    exact ((ContinuousLinearMap.apply ℝ NormPlane ((1,0):NormPlane)).continuous.comp
      (V1.fderiv_right (m:=0) (by decide)).continuous).fst.add
      (((ContinuousLinearMap.apply ℝ NormPlane ((0,1):NormPlane)).continuous.comp
        (V1.fderiv_right (m:=0) (by decide)).continuous).snd)
  have Xcost (x:NormPlane) : ‖X x‖≤(2*K)*‖x‖ := by
    have p₀ : |x.1|≤‖x‖ := by rw [Prod.norm_def,←Real.norm_eq_abs];exact le_max_left _ _
    have p₁ : |x.2|≤‖x‖ := by rw [Prod.norm_def,←Real.norm_eq_abs];exact le_max_right _ _
    have h (i:Fin 2) : |(C x)ᵀ i 0*x.1+(C x)ᵀ i 1*x.2|≤2*K*‖x‖ := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,Matrix.transpose_apply,Matrix.transpose_apply]
      exact (add_le_add (mul_le_mul (C0 x 0 i) p₀ (abs_nonneg _) k0)
        (mul_le_mul (C0 x 1 i) p₁ (abs_nonneg _) k0)).trans_eq (by ring)
    unfold X
    rw [norm_transverseAct_same_planar_product,normPlaneAct,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (h 0) (h 1)
  have rates (x:NormPlane) :=
    norm_same_planar_divergence_multiplier_coefficient_prices C x K (normTransverseRadius Z x) k0 (r x)
      (norm_original_transverse_radius_covers_both_coordinates Z x).2
      (fun i j=>Cvalue i j x) (C0 x) (C1 x)
  have cc (x:NormPlane) : |c x|≤C₀ :=
    (rates x).2.1.trans (by dsimp [C₀];nlinarith only [sq_nonneg K,k0])
  have C₀K : K≤C₀ := by dsimp [C₀];nlinarith only [sq_nonneg K,k0]
  have X₀ (x:NormPlane) : ‖X x‖≤C₀*‖x‖ :=
    (Xcost x).trans (mul_le_mul_of_nonneg_right
      (by dsimp [C₀];nlinarith only [sq_nonneg K,k0]) (norm_nonneg _))
  have sqv (x v:NormPlane) :
      normPlaneAct (C x 0 0) (C x 0 1) (C x 1 0) (C x 1 1)
        (normPlaneAct (C x 0 0) (C x 0 1) (C x 1 0) (C x 1 1) v)=(-c x) • v := by
    have P (i j:Fin 2) := congrFun (congrFun (sq x) i) j
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul] at P
    have q₀ := P 0 0
    have q₁ := P 0 1
    have q₂ := P 1 0
    have q₃ := P 1 1
    norm_num [Matrix.one_apply] at q₀ q₁ q₂ q₃
    apply Prod.ext <;> simp only [normPlaneAct,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    · linear_combination v.1*q₀+v.2*q₁
    · linear_combination v.1*q₂+v.2*q₃
  have Dr := norm_transverse_real_square_integrable Z (2*δ) K z1 (by positivity) k0 D
    hD.continuous (fun x=>by simpa only [show -1-2*δ/2= -1-δ by ring] using Dprice x)
  have Gr := norm_transverse_real_square_integrable Z (2*δ) K z1 (by positivity) k0 G
    hG.continuous (fun x=>by simpa only [show -1-2*δ/2= -1-δ by ring] using Gprice x)
  have B₀ (x:NormPlane) : (2*‖x‖*‖rem x‖)^2≤4*(H x)^2 := by
    have rX := norm_original_transverse_radius_covers_both_coordinates Z x
    have E : 0≤H x := mul_nonneg (r x).le (norm_nonneg _)
    have W : 2*‖x‖*‖rem x‖≤2*H x := by
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rX.2 (by norm_num : (0:ℝ)≤2))
        (norm_nonneg _)).trans_eq (by unfold H;ring)
    exact (pow_le_pow_left₀ (by positivity) W 2).trans_eq (by ring)
  have hW : Integrable (fun x=>(2*‖x‖*‖rem x‖)^2) :=
    (hrem.const_mul 4).mono' (((continuous_norm.const_mul 2).mul crem.norm).pow 2).aestronglyMeasurable (Eventually.of_forall fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact B₀ x)
  have wint := integral_mono hW (hrem.const_mul 4) B₀
  rw [integral_const_mul] at wint
  let B := C₀^2*(1+3*C₀)
  have Flux := norm_actual_D_multiplier_boundary_flux_from_same_decay D G c X Z δ C₀ z0 d0
    (k1.trans C₀K)
    (fun x=>(Dprice x).trans (mul_le_mul_of_nonneg_right C₀K (Real.rpow_nonneg (r x).le _)))
    (fun x=>(Gprice x).trans (mul_le_mul_of_nonneg_right C₀K (Real.rpow_nonneg (r x).le _))) cc X₀
  have Ee := killingTail_same_plane_normD_paid D G c X rem C₀ c0
    (hD.differentiable (by decide)) (hG.differentiable (by decide))
    (c1.differentiable (by decide)) (X1.differentiable (by decide))
    (fun x=>C x 0 0) (fun x=>C x 0 1) (fun x=>C x 1 0) (fun x=>C x 1 1)
    sqv (fun x=>norm_transverseAct_same_planar_product _ _)
    (fun x=>by rw [←norm_transverseAct_same_planar_product];exact mix x)
    (fun x=>(rates x).2.2.1.trans (by dsimp [C₀];nlinarith only [k0]))
    (fun x=>(rates x).2.2.2.trans (by dsimp [C₀];nlinarith only [sq_nonneg K]))
    X₀ Dr Gr hW δ B d0 (by unfold B;positivity) Flux divc
  have q : (∫x,D x^2)≤(C₀+3*C₀^2)*(∫x,G x^2)+12*(∫x,(H x)^2) := by
    linarith only [Ee,wint]
  unfold normPhysicalPlaneL2
  calc
    _≤Real.sqrt ((C₀+3*C₀^2)*(∫x,G x^2)+12*(∫x,(H x)^2)) := Real.sqrt_le_sqrt q
    _≤Real.sqrt ((C₀+3*C₀^2)*(∫x,G x^2))+Real.sqrt (12*(∫x,(H x)^2)) := by
      let a := (C₀+3*C₀^2)*(∫x,G x^2)
      let b := 12*(∫x,(H x)^2)
      change Real.sqrt (a+b)≤Real.sqrt a+Real.sqrt b
      have aa : 0≤a := mul_nonneg (by positivity) (integral_nonneg (fun _=>sq_nonneg _))
      have bb : 0≤b := mul_nonneg (by norm_num) (integral_nonneg (fun _=>sq_nonneg _))
      have hi := Real.sq_sqrt (add_nonneg aa bb)
      have ha := Real.sq_sqrt aa
      have hb := Real.sq_sqrt bb
      have hp := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
      have sums := add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
      by_contra! E
      have T := (sq_lt_sq₀ sums (Real.sqrt_nonneg (a+b))).2 E
      nlinarith only [T,ha,hb,hi,hp]
    _=_ := by rw [Real.sqrt_mul (by positivity : 0≤C₀+3*C₀^2),Real.sqrt_mul (by norm_num : (0:ℝ)≤12)]

end
end EMClassification
#print axioms EMClassification.norm_transverseAct_same_planar_product
#print axioms EMClassification.norm_actual_multiplier_D_energy_from_rows
