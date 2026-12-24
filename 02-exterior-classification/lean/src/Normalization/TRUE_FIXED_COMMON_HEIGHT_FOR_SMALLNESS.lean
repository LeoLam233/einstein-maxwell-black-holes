import TOD2_NORM_TRANSVERSE_TRUE_HEIGHT_SMALLNESS
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform quantifier order for the final physical planes.
Once the positive exponent and all native constants have
been fixed, one bound on Z simultaneously pays the original
chart collar, Gram, radial and helicity smallness. -/
namespace EMClassification
open Set Filter Function
open scoped Topology
noncomputable section
set_option maxRecDepth 4270
set_option maxHeartbeats 3750000

theorem norm_actual_uniform_height_pays_same_all_smallness
    (R K δ:ℝ) (k:1≤K) (d:0<δ) :
    ∃Z₀≥max 1 (2*R+1),∀Z≥Z₀,
      1≤Z ∧ R<Z/2 ∧ K*Z^(-δ:ℝ)≤1/720 ∧
        4*K*Z^(-δ:ℝ)≤1 ∧ 8*(K*Z^(-δ/2:ℝ))^2≤1 := by
  have k0 : 0<K := zero_lt_one.trans_le k
  let q := min (1/(720*K)) (min (1/(4*K)) (1/(8*K^2)))
  have q0 : 0<q := by unfold q;positivity
  have T := _root_.tendsto_rpow_neg_atTop d
  obtain ⟨Z₁,price⟩ := eventually_atTop.mp (T.eventually (Iio_mem_nhds q0))
  let Z₀ := max (max 1 (2*R+1)) Z₁
  refine ⟨Z₀,le_max_left _ _,fun Z hZ=>?_⟩
  have r1 : 1≤Z := (le_max_left (1:ℝ) _).trans ((le_max_left _ _).trans hZ)
  have z0 : 0<Z := zero_lt_one.trans_le r1
  have rr : R<Z/2 := by
    have h := (le_max_right (1:ℝ) (2*R+1)).trans ((le_max_left _ _).trans hZ)
    linarith only [h]
  have p : Z^(-δ:ℝ)≤q := (price Z ((le_max_right _ _).trans hZ)).le
  have p₀ : Z^(-δ:ℝ)≤1/(720*K) := p.trans (min_le_left _ _)
  have p₁ : Z^(-δ:ℝ)≤1/(4*K) := p.trans ((min_le_right _ _).trans (min_le_left _ _))
  have p₂ : Z^(-δ:ℝ)≤1/(8*K^2) := p.trans ((min_le_right _ _).trans (min_le_right _ _))
  have P₀ : K*Z^(-δ:ℝ)≤1/720 := (mul_le_mul_of_nonneg_left p₀ k0.le).trans_eq
    (by field_simp [k0.ne'])
  have P₁ : 4*K*Z^(-δ:ℝ)≤1 :=
    (mul_le_mul_of_nonneg_left p₁ (by positivity)).trans_eq (by field_simp [k0.ne'])
  have sq : (Z^(-δ/2:ℝ))^2=Z^(-δ:ℝ) := by rw [pow_two,←Real.rpow_add z0];congr 1;ring
  have P₂ : 8*(K*Z^(-δ/2:ℝ))^2≤1 := by
    rw [mul_pow,sq,←mul_assoc]
    exact (mul_le_mul_of_nonneg_left p₂ (by positivity)).trans_eq (by field_simp [k0.ne'])
  exact ⟨r1,rr,P₀,P₁,P₂⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_uniform_height_pays_same_all_smallness
