import TOD2_NORM_SAME_PHYSICAL_CIRCLE_PRICE_R4
import TOD2_NORM_ACTUAL_POLAR_CIRCULATION_ENERGY_R3
import TOD2_NORM_TRANSVERSE_FIELD_SQUARE_INTEGRABILITY_R4

/-! C30R L581–589 has now all the true same-plane consumers
here: one form, one complex potential, one physical circle,
the exact polar Jacobian, and the two paid derivative rows. -/
namespace EMClassification
open Set Filter MeasureTheory Tod4
open scoped Topology ContDiff Real
noncomputable section
set_option maxRecDepth 4260
set_option maxHeartbeats 2300000

theorem norm_same_physical_oneform_pair
    (form : SectionCovector NormPlane) (x w : NormPlane) :
    form x w=normDot w (normSameSectionTwist form x) := by
  have eq : w=w.1 • ((1,0):NormPlane)+w.2 • ((0,1):NormPlane) := by
    apply Prod.ext <;> simp
  conv_lhs => rw [eq]
  simp only [map_add,map_smul,smul_eq_mul,normDot,normSameSectionTwist]

theorem norm_same_planar_linear_op_control
    (L : NormPlane→L[ℝ]ℂ) : ‖L‖≤‖L (1,0)‖+‖L (0,1)‖ := by
  apply L.opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro x
  have x₀ : x=x.1 • ((1,0):NormPlane)+x.2 • ((0,1):NormPlane) := by
    apply Prod.ext <;> simp
  have a₁ : |x.1|≤‖x‖ := by rw [←Real.norm_eq_abs,Prod.norm_def]; exact le_max_left _ _
  have a₂ : |x.2|≤‖x‖ := by rw [←Real.norm_eq_abs,Prod.norm_def]; exact le_max_right _ _
  calc
    ‖L x‖=‖x.1 • L (1,0)+x.2 • L (0,1)‖ := by conv_lhs=>rw [x₀,map_add,map_smul,map_smul]
    _≤‖x.1 • L (1,0)‖+‖x.2 • L (0,1)‖ := norm_add_le _ _
    _≤‖x‖*‖L (1,0)‖+‖x‖*‖L (0,1)‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_right a₁ (norm_nonneg _))
        (mul_le_mul_of_nonneg_right a₂ (norm_nonneg _))
    _=_ := by ring

theorem norm_same_planar_derivative_dirichlet_bound
    (Φ : NormPlane→ℂ) (hΦ : ContDiff ℝ 2 Φ)
    (a : Integrable (fun x=>Complex.normSq (normTransversePhi₁ Φ x)))
    (b : Integrable (fun x=>Complex.normSq (normTransversePhi₂ Φ x))) :
    Integrable (fun x=>‖fderiv ℝ Φ x‖^2) ∧
      (∫x,‖fderiv ℝ Φ x‖^2)≤2*((∫x,Complex.normSq (normTransversePhi₁ Φ x))+
        (∫x,Complex.normSq (normTransversePhi₂ Φ x))) := by
  have c : Continuous (fun x=>‖fderiv ℝ Φ x‖^2) :=
    ((hΦ.fderiv_right (m:=1) (by decide)).continuous.norm).pow 2
  let B := fun x=>2*(Complex.normSq (normTransversePhi₁ Φ x)+Complex.normSq (normTransversePhi₂ Φ x))
  have I : Integrable B := (a.add b).const_mul 2
  have P (x : NormPlane) : ‖fderiv ℝ Φ x‖^2≤B x := by
    let L := fderiv ℝ Φ x
    have h := pow_le_pow_left₀ (norm_nonneg L) (norm_same_planar_linear_op_control L) 2
    have q := sq_nonneg (‖L (1,0)‖-‖L (0,1)‖)
    unfold B normTransversePhi₁ normTransversePhi₂
    rw [←Complex.sq_norm,←Complex.sq_norm]
    change ‖L‖^2≤2*(‖L (1,0)‖^2+‖L (0,1)‖^2)
    nlinarith only [h,q]
  have J : Integrable (fun x=>‖fderiv ℝ Φ x‖^2) := I.mono' c.aestronglyMeasurable
    (Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs,abs_pow,sq_abs] using P x)
  have F := integral_mono J I P
  unfold B at F
  rw [integral_const_mul,integral_add a b] at F
  exact ⟨J,F⟩

theorem norm_original_circle_last_weighted_twist_paid
    (form : SectionCovector NormPlane) (Φ : NormPlane→ℂ) (W : ℝ→ℝ)
    (of : Differentiable ℝ form) (hΦ : ContDiff ℝ 2 Φ)
    (w : ∀r>0,0≤W r ∧ W r≤1)
    (source : ∀x u v,sectionExteriorAt form x u v=
      4*(star (fderiv ℝ Φ x u)*fderiv ℝ Φ x v).im)
    (a : Integrable (fun x=>Complex.normSq (normTransversePhi₁ Φ x)))
    (b : Integrable (fun x=>Complex.normSq (normTransversePhi₂ Φ x)))
    (hV : Integrable (fun x=>normDot (normPlanarTwistRadial W x)
      (normPlanarTwistJT (normSameSectionTwist form x)))) :
    |∫x,normDot (normPlanarTwistRadial W x) (normPlanarTwistJT (normSameSectionTwist form x))|≤
      (8*Real.pi)*((∫x,Complex.normSq (normTransversePhi₁ Φ x))+
        (∫x,Complex.normSq (normTransversePhi₂ Φ x))) := by
  obtain ⟨D,E⟩ := norm_same_planar_derivative_dirichlet_bound Φ hΦ a b
  have k : 0≤4*Real.pi := by positivity
  have J := norm_actual_polar_circulation_controls_weighted_twist W (normSameSectionTwist form)
    (fun x=>‖fderiv ℝ Φ x‖^2) (4*Real.pi) k w (fun x=>sq_nonneg _) D hV (by
      intro r hr
      simpa only [←norm_same_physical_oneform_pair] using
        norm_original_twist_same_circle_actual_energy form Φ of hΦ source r hr)
  exact J.trans ((mul_le_mul_of_nonneg_left E k).trans_eq (by ring))

end
end EMClassification
#print axioms EMClassification.norm_same_physical_oneform_pair
#print axioms EMClassification.norm_same_planar_derivative_dirichlet_bound
#print axioms EMClassification.norm_original_circle_last_weighted_twist_paid

