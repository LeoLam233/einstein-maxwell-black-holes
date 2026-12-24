import TOD2_NORM_ACTUAL_FINAL_RADIAL_TRANSPOSE_PRICES_R3
import TOD2_NORM_TRUE_RADIAL_VECTOR_C1_AT_CENTER_R5
import TOD2_NORM_SAME_PHYSICAL_PLANE_CIRCLE_BUDGET_R2
import TOD2_NORM_ORIGINAL_FINAL_STOKES_PRICE_R4
import TOD2_NORM_COLLAR_ALL_NATIVE_WEIGHT_UNIFORM_R2

/-! Final C30R Stokes step on one specific plane.
The original measured decay pays all integrations and the
genuine rectangular boundary; the signed circle identity
uses the very same pulled form and Maxwell potential. -/
namespace EMClassification
open Set Filter Function Matrix Tod4 MeasureTheory
open scoped ContDiff Topology Matrix BigOperators ComplexConjugate
noncomputable section
set_option maxRecDepth 4890
set_option maxHeartbeats 4880000

theorem norm_true_plane_inverse_radius_abs_boundary
    (J:NormPlane→NormPlane) (Z δ K:ℝ) (d:0<δ) (k:0≤K)
    (a:∀x,‖J x‖≤K*(normTransverseRadius Z x)^(-1-δ:ℝ)) :
    ∀r:ℝ,1≤r→∀u∈Icc (-r) r,
      |(J (r,u)).1|≤K*r^(-1-δ:ℝ) ∧ |(J (-r,u)).1|≤K*r^(-1-δ:ℝ) ∧
      |(J (u,r)).2|≤K*r^(-1-δ:ℝ) ∧ |(J (u,-r)).2|≤K*r^(-1-δ:ℝ) := by
  intro r r1 u _
  have r0 : 0<r := zero_lt_one.trans_le r1
  have b (x:NormPlane) (h:r≤‖x‖) : ‖J x‖≤K*r^(-1-δ:ℝ) :=
    (a x).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos r0
      (h.trans (norm_original_transverse_radius_covers_both_coordinates Z x).2) (by linarith only [d])) k)
  have l (x:NormPlane) : |x.1|≤‖x‖ := by rw [←Real.norm_eq_abs,Prod.norm_def];exact le_max_left _ _
  have s (x:NormPlane) : |x.2|≤‖x‖ := by rw [←Real.norm_eq_abs,Prod.norm_def];exact le_max_right _ _
  have h₁ : r≤‖(r,u)‖ := by simpa only [abs_of_pos r0] using l (r,u)
  have h₂ : r≤‖(-r,u)‖ := by simpa only [abs_neg,abs_of_pos r0] using l (-r,u)
  have h₃ : r≤‖(u,r)‖ := by simpa only [abs_of_pos r0] using s (u,r)
  have h₄ : r≤‖(u,-r)‖ := by simpa only [abs_neg,abs_of_pos r0] using s (u,-r)
  exact ⟨(l _).trans (b _ h₁),(l _).trans (b _ h₂),(s _).trans (b _ h₃),(s _).trans (b _ h₄)⟩

theorem norm_actual_same_plane_final_Stokes_physical_fields
    (f D G:NormPlane→ℝ) (A ell:NormPlane→NormPlane)
    (C:NormPlane→TransverseMatrix) (form:SectionCovector NormPlane) (φ:NormPlane→ℂ)
    (Z δ K:ℝ) (z1:1≤Z) (d:0<δ) (d₁:δ≤2) (k:1≤K)
    (f1:Differentiable ℝ f) (a1:Continuous A) (dr:Continuous D) (gr:Continuous G) (lr:Continuous ell)
    (C1:∀i j,ContDiff ℝ 1 (fun x=>C x i j))
    (W1:Differentiable ℝ form) (φ2:ContDiff ℝ 2 φ)
    (fpos:∀x,0<f x)
    (fprice:∀x,f x≤K*(normTransverseRadius Z x)^(-δ:ℝ))
    (C0:∀x i j,|C x i j|≤K)
    (CE0:∀x i j,|C x i j-normTransverseJ i j|≤K*(normTransverseRadius Z x)^(-δ:ℝ))
    (CE1:∀x i j k,|fderiv ℝ (fun y=>C y i j) x (normPlanarBasis k)|≤
      K*(normTransverseRadius Z x)^(-1-δ:ℝ))
    (L:∀x,‖ell x‖≤K*(normTransverseRadius Z x)^(-1-δ:ℝ))
    (W:∀x,‖normSameSectionTwist form x‖≤K*(normTransverseRadius Z x)^(-1-δ:ℝ))
    (iD:Integrable (fun x=>D x^2)) (iG:Integrable (fun x=>G x^2))
    (iA:Integrable (fun x=>(‖A x‖/normTransverseRadius Z x)^2))
    (i₀:Integrable (fun x=>Complex.normSq (normTransversePhi₁ φ x)))
    (i₁:Integrable (fun x=>Complex.normSq (normTransversePhi₂ φ x)))
    (Green:∀x u v,sectionExteriorAt form x u v=4*(star (fderiv ℝ φ x u)*fderiv ℝ φ x v).im)
    (twist:∀x,normSameSectionTwist form x=D x • A x+
      normTransverseAct (C x) (normGrad f x-G x • A x)+f x • ell x) :
    let V := normActualRadialVector Z δ
    let Y := normActualStokesTranspose C V
    let U₂ := (∫x,Complex.normSq (normTransversePhi₁ φ x))+(∫x,Complex.normSq (normTransversePhi₂ φ x))
    let P₂ := ∫x,f x*normTransverseWeight Z δ x
    let B := 2*K+1
    Continuous (normDiv Y) ∧
    (∀x,|normDiv Y x-δ*Z^δ*normTransverseWeight Z δ x|≤40*K*normTransverseWeight Z δ x) ∧
    Integrable (fun x=>f x*normTransverseWeight Z δ x) ∧ 0<P₂ ∧
    |∫x,f x*normDiv Y x|≤8*Real.pi*U₂+
      B^2*(2*(∫x,(‖A x‖/normTransverseRadius Z x)^2)+(∫x,D x^2)+(∫x,G x^2)+2*P₂) := by
  intro V Y U₂ P₂ B
  have z0 : 0<Z := zero_lt_one.trans_le z1
  have k0 : 0≤K := zero_le_one.trans k
  let R := normTransverseRadius Z
  let w := normTransverseWeight Z δ
  have R0 (x:NormPlane) : 0<R x := norm_transverse_physical_radius_pos Z z0 x
  have R1 (x:NormPlane) : 1≤R x := z1.trans
    ((le_abs_self Z).trans (norm_original_transverse_radius_covers_both_coordinates Z x).1)
  have fb (x:NormPlane) : f x≤K := by
    exact (fprice x).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos (R1 x) (neg_nonpos.mpr d.le)) k0).trans_eq (mul_one _))
  have V1 : ContDiff ℝ 1 V := norm_actual_radial_vector_contDiff Z δ z0
  have value (x:NormPlane) := norm_actual_radial_multiplier_uniform_cartesian_price Z δ z0 d.le d₁ x
  obtain ⟨YR,cY,sizes,positive⟩ := norm_actual_stokes_div_transposed_paid C V Z δ K K z0 k0 k0 C1 V1
    (fun x=>(value x).1) (fun x=>(value x).2) (norm_actual_radial_divergence_weight Z δ z0) C0 CE0 CE1
  obtain ⟨fI,p0⟩ := norm_transverse_positive_actual_weighted_lapse Z δ K z1 d k0 f f1.continuous fpos fb
  have first x : |f x*normDiv Y x|≤
      (40*K+|δ*Z^δ|)*(f x*w x) := by
    rw [abs_mul,abs_of_pos (fpos x)]
    have u := positive x
    have r : 0≤w x := Real.rpow_nonneg (R0 x).le _
    have q := abs_add_le (normDiv Y x-δ*Z^δ*w x) (δ*Z^δ*w x)
    have h : |normDiv Y x|≤(40*K+|δ*Z^δ|)*w x := by
      rw [sub_add_cancel,abs_mul,abs_of_nonneg r] at q
      exact (q.trans (add_le_add u le_rfl)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left h (fpos x).le).trans_eq (by ring)
  have yI : Integrable (fun x=>f x*normDiv Y x) :=
    (fI.const_mul (40*K+|δ*Z^δ|)).mono' (f1.continuous.mul cY).aestronglyMeasurable
      (Eventually.of_forall fun x=>by
        simpa only [Real.norm_eq_abs, w, normTransverseWeight] using first x)
  let Ω := normSameSectionTwist form
  let JT := fun x=>normPlanarTwistJT (Ω x)
  let S := fun x=>normDot (V x) (JT x)
  have Wc : Continuous Ω := (W1.continuous.clm_apply continuous_const).prodMk
    (W1.continuous.clm_apply continuous_const)
  have Jc : Continuous JT := Wc.snd.prodMk Wc.fst.neg
  have Sc : Continuous S := (V1.continuous.fst.mul Jc.fst).add (V1.continuous.snd.mul Jc.snd)
  have Sprice (x:NormPlane) : |S x|≤2*K*w x := by
    have Eq : ‖JT x‖=‖Ω x‖ := by simp [JT,normPlanarTwistJT,Prod.norm_def,max_comm]
    refine (norm_planeDot_sup_price (V x) (JT x)).trans ?_
    rw [Eq]
    have H := mul_le_mul (value x).1 (W x) (norm_nonneg _) (inv_nonneg.mpr (R0 x).le)
    calc
      _≤2*((R x)⁻¹*(K*(R x)^(-1-δ:ℝ))) := by
        simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ)≤2))
      _=2*K*w x := by
        change 2*((R x)⁻¹*(K*(R x)^(-1-δ:ℝ)))=2*K*(R x)^(-2-δ:ℝ)
        rw [←Real.rpow_neg_one]
        have p : (R x)^(-1:ℝ)*(K*(R x)^(-1-δ:ℝ))=
          K*((R x)^(-1:ℝ)*(R x)^(-1-δ:ℝ)) := by ring
        rw [p,←Real.rpow_add (R0 x),show (-1:ℝ)+(-1-δ)= -2-δ by ring]
        ring
  have iS : Integrable S :=
    ((norm_transverse_actual_weight_integrable Z δ z1 d).const_mul (2*K)).mono' Sc.aestronglyMeasurable
      (Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs,w,normTransverseWeight] using Sprice x)
  let w₀ := fun ρ:ℝ=>normNullRadialProfile Z δ (ρ^2)
  have we : normPlanarTwistRadial w₀=V :=
    funext fun x=>(norm_actual_radial_vector_is_polar_multiplier Z δ x).symm
  have wp (r:ℝ) (_:0<r) : 0≤w₀ r ∧ w₀ r≤1 := by
    unfold w₀ normNullRadialProfile
    have b : (1:ℝ)≤1+r^2/Z^2 := le_add_of_nonneg_right (by positivity)
    exact ⟨sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos b (by linarith only [d])),
      sub_le_self _ (Real.rpow_nonneg (zero_le_one.trans b) _)⟩
  have Sbound := norm_original_circle_last_weighted_twist_paid form φ w₀ W1 φ2 wp Green i₀ i₁
    (by rw [we];exact iS)
  rw [we] at Sbound
  have WY (x:NormPlane) : ‖f x • Y x‖≤(2*K^2)*(R x)^(-1-δ:ℝ) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (fpos x)]
    have q := mul_le_mul (fprice x) (sizes x).2 (norm_nonneg (Y x)) (mul_nonneg k0 (Real.rpow_nonneg (R0 x).le (-δ:ℝ)))
    refine q.trans_eq ?_
    rw [div_eq_mul_inv,←Real.rpow_neg_one]
    have h : K*(R x)^(-δ:ℝ)*(2*K*(R x)^(-1:ℝ))=2*K^2*((R x)^(-δ:ℝ)*(R x)^(-1:ℝ)) := by ring
    rw [h,←Real.rpow_add (R0 x)]
    rw [show (-δ:ℝ)+(-1)= -1-δ by ring]
  have Jread (x:NormPlane) : normTransverseAct normTransverseJᵀ (Ω x)=JT x := by
    simp [JT,normPlanarTwistJT,normTransverseAct,normPlaneAct,normTransverseJ,Matrix.transpose_apply]
  have row (x:NormPlane) :
      S x=normDot (normGrad f x) (Y x)+
      (D x*normDot (normTransverseAct normTransverseJ (V x)) (A x)
        -G x*normDot (Y x) (A x)+f x*normDot (normTransverseAct normTransverseJ (V x)) (ell x)) := by
    have a := norm_original_final_radial_transpose_read (C x) (A x) (V x) (normGrad f x) (ell x) (D x) (G x) (f x)
    change normDot (V x) (normTransverseAct normTransverseJᵀ _) = _ at a
    rw [←twist x,Jread] at a
    unfold S Y normActualStokesTranspose
    rw [norm_transverse_act_mul]
    linarith only [a]
  refine ⟨cY,positive,fI,p0,?_⟩
  have B1 : 1≤B := by unfold B;linarith only [k]
  have BY (x:NormPlane) : ‖Y x‖≤B/R x := (sizes x).2.trans
    (div_le_div_of_nonneg_right (by unfold B;linarith) (R0 x).le)
  have BJ (x:NormPlane) : ‖normTransverseAct normTransverseJ (V x)‖≤B/R x :=
    (sizes x).1.trans (div_le_div_of_nonneg_right B1 (R0 x).le)
  have bL (x:NormPlane) : ‖ell x‖≤B*(R x)^(-1-δ:ℝ) :=
    (L x).trans (mul_le_mul_of_nonneg_right (by unfold B;linarith only [k]) (Real.rpow_nonneg (R0 x).le _))
  have result := norm_original_final_Stokes_integrated_price f Y A
    (fun x=>normTransverseAct normTransverseJ (V x)) ell D G S Z δ B z0 d B1 f1
    (YR.differentiable (by decide)) a1 dr gr
    (norm_actual_planar_matrix_bundle_C1 (fun _=>normTransverseJ) V (fun _ _=>contDiff_const) V1).continuous lr
    (fun x=>(fpos x).le) iA iD iG fI iS yI BJ BY bL row (2*K^2) (by positivity)
    (norm_true_plane_inverse_radius_abs_boundary (fun x=>f x • Y x) Z δ (2*K^2) d (by positivity) WY)
  linarith only [result,Sbound]

end
end EMClassification
#print axioms EMClassification.norm_true_plane_inverse_radius_abs_boundary
#print axioms EMClassification.norm_actual_same_plane_final_Stokes_physical_fields
