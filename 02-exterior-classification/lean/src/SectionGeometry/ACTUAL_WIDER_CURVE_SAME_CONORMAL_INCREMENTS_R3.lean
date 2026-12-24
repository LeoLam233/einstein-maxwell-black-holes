import TOD4_S1_ACTUAL_STRICT_DUAL_UNIFORM_ON_SHRINKING_WIDER_UNIT_CONES_R2
import TOD4_S1_ACTUAL_CAUSAL_CURVE_STRICT_CONORMAL_CROSSING

open Set Filter Function MeasureTheory Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Pay the strict conormal speed on the original ambient
velocity. The widened defect scales quadratically under the
auxiliary Euclidean normalization; the observer pairing
retains its true sign. -/
theorem actualS1_wider_physical_velocity_pays_same_test_clock
    (G : Cov2) (V : SpaceTimeModel→SpaceTimeModel)
    (ℓ : SpaceTimeModel→L[ℝ]ℝ) (x v : SpaceTimeModel)
    (ε c : ℝ) (ε0 : 0<ε) (c0 : 0<c)
    (H : ∀ w,‖w‖=1→chartB G x w w≤ε→
      chartB G x w (V x)≤0→ε<ℓ w)
    (sp : c≤‖v‖) (cone : chartB G x v v≤ε*‖v‖^2)
    (future : chartB G x v (V x)≤0) :
    ε*c≤ℓ v := by
  have v0 : 0<‖v‖ := c0.trans_le sp
  let a := ‖v‖⁻¹
  have a0 : 0<a := inv_pos.mpr v0
  let w := a • v
  have W : ‖w‖=1 := by
    rw [show w=a • v from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos a0]
    exact inv_mul_cancel₀ v0.ne'
  have A : chartB G x w w≤ε := by
    change chartB G x (a • v) (a • v)≤ε
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    calc
      _≤a*(a*(ε*‖v‖^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cone a0.le) a0.le
      _=ε*((a*‖v‖)^2) := by ring
      _=ε := by rw [show a*‖v‖=1 from inv_mul_cancel₀ v0.ne',one_pow,mul_one]
  have B : chartB G x w (V x)≤0 := by
    change chartB G x (a • v) (V x)≤0
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos a0.le future
  have P := (H w W A B).le
  change ε≤ℓ (a • v) at P
  rw [map_smul,smul_eq_mul,show a*ℓ v=ℓ v/‖v‖ by dsimp only [a]; exact (div_eq_inv_mul _ _).symm] at P
  exact (mul_le_mul_of_nonneg_left sp ε0.le).trans ((le_div_iff₀ v0).mp P)

theorem actualS1_wider_Lipschitz_curve_same_load_clock_chord
    (G : Cov2) (V : SpaceTimeModel→SpaceTimeModel) (ℓ : SpaceTimeModel→L[ℝ]ℝ)
    (γ : ℝ→SpaceTimeModel) (a b ε c : ℝ) (ε0 : 0<ε) (c0 : 0<c)
    {C : NNReal} (lip : LipschitzOnWith C γ (Ioo a b))
    (clock : ∀ t∈Ioo a b,∀ w,‖w‖=1→chartB G (γ t) w w≤ε→
      chartB G (γ t) w (V (γ t))≤0→ε<ℓ w)
    (vel : ∀ᵐ t ∂(volume : Measure ℝ),t∈Ioo a b→
      DifferentiableAt ℝ γ t ∧ c≤‖deriv γ t‖ ∧
      chartB G (γ t) (deriv γ t) (deriv γ t)≤ε*‖deriv γ t‖^2 ∧
      chartB G (γ t) (deriv γ t) (V (γ t))≤0) :
    ∀ s∈Ioo a b,∀ t∈Ioo a b,s≤t→ε*c*(t-s)≤ℓ (γ t-γ s) := by
  let f := ℓ∘γ
  have lc : LipschitzOnWith (‖ℓ‖₊*C) f (Ioo a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s S t T
    calc
      dist (f s) (f t)≤(‖ℓ‖₊:ℝ)*dist (γ s) (γ t) := ℓ.lipschitzWith.dist_le_mul (γ s) (γ t)
      _≤(‖ℓ‖₊:ℝ)*((C:ℝ)*dist s t) :=
        mul_le_mul_of_nonneg_left (lip.dist_le_mul s S t T) (NNReal.coe_nonneg _)
      _=_ := by rw [NNReal.coe_mul,mul_assoc]
  have M : ∀ᵐ t ∂(volume : Measure ℝ),t∈Ioo a b→ε*c≤deriv f t := by
    filter_upwards [vel] with t T h
    obtain ⟨D,S,Q,P⟩ := T h
    rw [(ℓ.hasFDerivAt.comp_hasDerivAt t D.hasDerivAt).deriv]
    exact actualS1_wider_physical_velocity_pays_same_test_clock G V ℓ (γ t) (deriv γ t)
      ε c ε0 c0 (clock t h) S Q P
  intro s S t T st
  rw [map_sub]
  exact actualS1_strict_ae_conormal_price_integrates_on_the_same_curve a b (ε*c) f lc M s t S T st

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_wider_physical_velocity_pays_same_test_clock
#print axioms EMClassification.Tod4.actualS1_wider_Lipschitz_curve_same_load_clock_chord