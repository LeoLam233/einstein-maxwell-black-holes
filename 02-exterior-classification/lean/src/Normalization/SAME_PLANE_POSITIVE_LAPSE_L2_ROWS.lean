import TOD2_NORM_PHYSICAL_PLANE_FINITE_ENERGY_R2
import TOD2_NORM_TRANSVERSE_FIELD_SQUARE_INTEGRABILITY_R4
import TOD2_NORM_TRUE_PLANE_MAXWELL_U_ABSORPTION_R3

/-! The positive weighted lapse and the size of the original
pair of Maxwell derivatives are the actual L² carriers.
Every row shadow has a square integral and the same norm;
no integration assumption is added for the shadow. -/
namespace EMClassification
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
noncomputable section
set_option maxRecDepth 4420
set_option maxHeartbeats 3600000

theorem norm_same_plane_L2_shadow
    (f g:NormPlane→ℝ) (F:AEStronglyMeasurable f volume)
    (G:Integrable (fun x=>g x^2)) (K:ℝ) (k:0≤K)
    (point:∀x,|f x|≤K*|g x|) :
    Integrable (fun x=>f x^2) ∧ normPhysicalPlaneL2 f≤K*normPhysicalPlaneL2 g := by
  have b (x:NormPlane) : f x^2≤K^2*g x^2 := by
    have q := pow_le_pow_left₀ (abs_nonneg _) (point x) 2
    rwa [sq_abs,mul_pow,sq_abs] at q
  have I : Integrable (fun x=>f x^2) :=
    (G.const_mul (K^2)).mono' (F.pow 2) (Eventually.of_forall fun x=>by
      simpa only [Real.norm_eq_abs,abs_pow,sq_abs] using b x)
  have A := integral_mono I (G.const_mul (K^2)) b
  rw [integral_const_mul,←norm_physical_plane_l2_sq,←norm_physical_plane_l2_sq,←mul_pow] at A
  exact ⟨I,le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0)
    (mul_nonneg k (norm_physical_plane_l2_nonneg _)) A⟩

theorem norm_same_plane_exact_Maxwell_pair_L2
    (φ:NormPlane→ℂ) (Z δ K:ℝ) (z:1≤Z) (d:0<δ) (k:0≤K)
    (hφ:ContDiff ℝ 2 φ)
    (p₀:∀x,‖normTransversePhi₁ φ x‖≤K*normTransverseRadius Z x^(-1-δ/2:ℝ))
    (p₁:∀x,‖normTransversePhi₂ φ x‖≤K*normTransverseRadius Z x^(-1-δ/2:ℝ)) :
    let U := fun x=>Real.sqrt (Complex.normSq (normTransversePhi₁ φ x)+Complex.normSq (normTransversePhi₂ φ x))
    Continuous U ∧ Integrable (fun x=>U x^2) ∧
      normPhysicalPlaneL2 U=Real.sqrt ((∫x,Complex.normSq (normTransversePhi₁ φ x))+
        (∫x,Complex.normSq (normTransversePhi₂ φ x))) ∧
      ∀x,‖normTransversePhi₁ φ x‖≤U x ∧ ‖normTransversePhi₂ φ x‖≤U x := by
  intro U
  have S := (hφ.fderiv_right (m:=1) (by decide)).continuous
  have c₀ : Continuous (normTransversePhi₁ φ) :=
    (ContinuousLinearMap.apply ℝ ℂ ((1,0):NormPlane)).continuous.comp S
  have c₁ : Continuous (normTransversePhi₂ φ) :=
    (ContinuousLinearMap.apply ℝ ℂ ((0,1):NormPlane)).continuous.comp S
  have Uc : Continuous U :=
    ((Complex.continuous_normSq.comp c₀).add (Complex.continuous_normSq.comp c₁)).sqrt
  obtain ⟨a,b,_⟩ := norm_transverse_actual_three_Maxwell_integrals Z δ K K z d k k φ c₀ c₁ p₀ p₁
  have sq (x:NormPlane) :
      U x^2=Complex.normSq (normTransversePhi₁ φ x)+Complex.normSq (normTransversePhi₂ φ x) := by
    apply Real.sq_sqrt
    exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have I : Integrable (fun x=>U x^2) := by simp only [sq]; exact a.add b
  have Ψ : (fun x=>U x^2)=(fun x=>Complex.normSq (normTransversePhi₁ φ x)+
      Complex.normSq (normTransversePhi₂ φ x)) := funext sq
  refine ⟨Uc,I,?_,fun x=>?_⟩
  · unfold normPhysicalPlaneL2
    rw [Ψ,integral_add a b]
  · have q₁ : ‖normTransversePhi₁ φ x‖^2=Complex.normSq (normTransversePhi₁ φ x) := Complex.sq_norm _
    have q₂ : ‖normTransversePhi₂ φ x‖^2=Complex.normSq (normTransversePhi₂ φ x) := Complex.sq_norm _
    constructor <;> apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Real.sqrt_nonneg _) <;>
      rw [sq]
    · rw [q₁]; exact le_add_of_nonneg_right (Complex.normSq_nonneg _)
    · rw [q₂]; exact le_add_of_nonneg_left (Complex.normSq_nonneg _)

end
end EMClassification
#print axioms EMClassification.norm_same_plane_L2_shadow
#print axioms EMClassification.norm_same_plane_exact_Maxwell_pair_L2
