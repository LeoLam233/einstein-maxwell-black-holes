import TOD2_NORM_TRANSVERSE_PHYSICAL_WEIGHT_INTEGRABLE_R2
import TOD2_NORM_TRANSVERSE_MAXWELL_ENERGY_R3

/-! The three Maxwell energy integrals use the same physical
transverse R. Both ordinary derivatives and the complex
combination are integrable by the same actual decay. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 3910

theorem norm_transverse_exact_square_weight
    (Z δ : ℝ) (hZ : 0<Z) (p : NormPlane) :
    (normTransverseRadius Z p^(-1-δ/2:ℝ))^2=normTransverseRadius Z p^(-2-δ:ℝ) := by
  rw [pow_two,←Real.rpow_add (norm_transverse_physical_radius_pos Z hZ p)]
  congr 1
  ring

theorem norm_transverse_actual_complex_square_integrable
    (Z δ C : ℝ) (hZ : 1≤Z) (δ0 : 0<δ) (_C0 : 0≤C)
    (g : NormPlane→ℂ) (cg : Continuous g)
    (small : ∀p,‖g p‖≤C*normTransverseRadius Z p^(-1-δ/2:ℝ)) :
    Integrable (fun p=>Complex.normSq (g p)) := by
  have I := (norm_transverse_actual_weight_integrable Z δ hZ δ0).const_mul (C^2)
  have E : Continuous (fun p=>Complex.normSq (g p)) := Complex.continuous_normSq.comp cg
  refine I.mono' E.aestronglyMeasurable (Eventually.of_forall (fun p=>?_))
  rw [Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _),←Complex.sq_norm]
  have h := small p
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
  rw [mul_pow,norm_transverse_exact_square_weight Z δ (zero_lt_one.trans_le hZ)]

theorem norm_transverse_real_square_integrable
    (Z δ C : ℝ) (hZ : 1≤Z) (δ0 : 0<δ) (_C0 : 0≤C)
    (g : NormPlane→ℝ) (cg : Continuous g)
    (small : ∀p,|g p|≤C*normTransverseRadius Z p^(-1-δ/2:ℝ)) :
    Integrable (fun p=>(g p)^2) := by
  have I := (norm_transverse_actual_weight_integrable Z δ hZ δ0).const_mul (C^2)
  refine I.mono' (cg.pow 2).aestronglyMeasurable (Eventually.of_forall (fun p=>?_))
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (small p) 2).trans_eq ?_
  rw [mul_pow,norm_transverse_exact_square_weight Z δ (zero_lt_one.trans_le hZ)]

theorem norm_transverse_actual_three_Maxwell_integrals
    (Z δ A B : ℝ) (hZ : 1≤Z) (δ0 : 0<δ) (a0 : 0≤A) (b0 : 0≤B)
    (φ : NormPlane→ℂ)
    (c₁ : Continuous (normTransversePhi₁ φ)) (c₂ : Continuous (normTransversePhi₂ φ))
    (s₁ : ∀p,‖normTransversePhi₁ φ p‖≤A*normTransverseRadius Z p^(-1-δ/2:ℝ))
    (s₂ : ∀p,‖normTransversePhi₂ φ p‖≤B*normTransverseRadius Z p^(-1-δ/2:ℝ)) :
    Integrable (fun p=>Complex.normSq (normTransversePhi₁ φ p)) ∧
    Integrable (fun p=>Complex.normSq (normTransversePhi₂ φ p)) ∧
    Integrable (fun p=>Complex.normSq (normTransversePhi₁ φ p+Complex.I*normTransversePhi₂ φ p)) := by
  refine ⟨norm_transverse_actual_complex_square_integrable Z δ A hZ δ0 a0 (normTransversePhi₁ φ) c₁ s₁,
    norm_transverse_actual_complex_square_integrable Z δ B hZ δ0 b0 (normTransversePhi₂ φ) c₂ s₂,?_⟩
  apply norm_transverse_actual_complex_square_integrable Z δ (A+B) hZ δ0 (add_nonneg a0 b0) _
    (c₁.add (continuous_const.mul c₂))
  intro p
  refine (norm_add_le _ _).trans ?_
  change ‖normTransversePhi₁ φ p‖+‖Complex.I*normTransversePhi₂ φ p‖≤_
  rw [norm_mul,Complex.norm_I,one_mul,add_mul]
  exact add_le_add (s₁ p) (s₂ p)

end
end EMClassification
#print axioms EMClassification.norm_transverse_exact_square_weight
#print axioms EMClassification.norm_transverse_actual_three_Maxwell_integrals

