import TOD2_NORM_SAME_PLANE_D_R5
import TOD2_NORM_TRANSVERSE_TRUE_HEIGHT_SMALLNESS

/-! The boundary term in the actual double multiplier
tends to zero from the original pointwise D,G prices.
There is no separately postulated boundary limit. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped ContDiff BigOperators
noncomputable section
set_option maxRecDepth 4770
set_option maxHeartbeats 4200000

theorem norm_actual_D_multiplier_boundary_flux_from_same_decay
    (D G c:NormPlane→ℝ) (X:NormPlane→NormPlane) (Z δ K:ℝ)
    (_z0:0<Z) (d0:0<δ) (k1:1≤K)
    (Dprice:∀p,|D p|≤K*(normTransverseRadius Z p)^(-1-δ:ℝ))
    (Gprice:∀p,|G p|≤K*(normTransverseRadius Z p)^(-1-δ:ℝ))
    (cp:∀p,|c p|≤K) (Xp:∀p,‖X p‖≤K*‖p‖) :
    let J := fun p:NormPlane=>(D p^2-c p*G p^2) • p-(2*D p*G p) • X p
    let B := K^2*(1+3*K)
    ∀r:ℝ,1≤r→∀u∈Icc (-r) r,
      |(J (r,u)).1|≤B*r^(-1-δ:ℝ) ∧ |(J (-r,u)).1|≤B*r^(-1-δ:ℝ) ∧
      |(J (u,r)).2|≤B*r^(-1-δ:ℝ) ∧ |(J (u,-r)).2|≤B*r^(-1-δ:ℝ) := by
  intro J B r hr u hu
  have hK : 0≤K := (zero_le_one : (0:ℝ)≤1).trans k1
  have r0 : 0<r := zero_lt_one.trans_le hr
  have Rcost (p:NormPlane) (pᵣ:‖p‖=r) : ‖J p‖≤B*r^(-1-δ:ℝ) := by
    have R : r≤normTransverseRadius Z p := by
      rw [←pᵣ]
      exact (norm_original_transverse_radius_covers_both_coordinates Z p).2
    have w : (normTransverseRadius Z p)^(-1-δ:ℝ)≤r^(-1-δ:ℝ) :=
      Real.rpow_le_rpow_of_nonpos r0 R (by linarith only [d0])
    let E := K*r^(-1-δ:ℝ)
    have E₀ : 0≤E := mul_nonneg hK (Real.rpow_nonneg r0.le _)
    have d : |D p|≤E := (Dprice p).trans (mul_le_mul_of_nonneg_left w hK)
    have g : |G p|≤E := (Gprice p).trans (mul_le_mul_of_nonneg_left w hK)
    have d₂ : (D p)^2≤E^2 := by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) d 2
    have g₂ : (G p)^2≤E^2 := by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) g 2
    have dg := mul_le_mul d g (abs_nonneg _) E₀
    have A : |D p^2-c p*G p^2|≤(1+K)*E^2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (sq_nonneg (D p)),abs_of_nonneg (sq_nonneg (G p))]
      have j := mul_le_mul (cp p) g₂ (sq_nonneg _) hK
      nlinarith only [d₂,j]
    have B₀ : |2*D p*G p|≤2*E^2 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      nlinarith only [dg]
    have xy := Xp p
    rw [pᵣ] at xy
    have e : ‖J p‖≤((1+K)*E^2)*r+(2*E^2)*(K*r) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,pᵣ]
      exact add_le_add (mul_le_mul_of_nonneg_right A r0.le)
        (mul_le_mul B₀ xy (norm_nonneg _) (by positivity))
    have rpow : (r^(-1-δ:ℝ))^2*r≤r^(-1-δ:ℝ) := calc
      _=r^(-1-2*δ:ℝ) := by
        calc
          _=r^((-1-δ)+(-1-δ):ℝ)*r^(1:ℝ) := by rw [pow_two,←Real.rpow_add r0,Real.rpow_one]
          _=_ := by rw [←Real.rpow_add r0]; congr 1; ring
      _≤_ := Real.rpow_le_rpow_of_exponent_le hr (by linarith only [d0])
    refine e.trans ?_
    have z := mul_le_mul_of_nonneg_left rpow (show 0≤B by dsimp [B];positivity)
    convert z using 1
    unfold E B
    ring
  have uR : |u|≤r := abs_le.mpr hu
  have pᵣ : ‖(r,u)‖=r := by rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos r0,max_eq_left uR]
  have nᵣ : ‖(-r,u)‖=r := by rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,abs_of_pos r0,max_eq_left uR]
  have pᵤ : ‖(u,r)‖=r := by rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos r0,max_eq_right uR]
  have nᵤ : ‖(u,-r)‖=r := by rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,abs_of_pos r0,max_eq_right uR]
  have l (p:NormPlane) : |p.1|≤‖p‖ := by rw [←Real.norm_eq_abs,Prod.norm_def];exact le_max_left _ _
  have rightCoord (p:NormPlane) : |p.2|≤‖p‖ := by rw [←Real.norm_eq_abs,Prod.norm_def];exact le_max_right _ _
  exact ⟨(l _).trans (Rcost _ pᵣ),(l _).trans (Rcost _ nᵣ),(rightCoord _).trans (Rcost _ pᵤ),(rightCoord _).trans (Rcost _ nᵤ)⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_D_multiplier_boundary_flux_from_same_decay
