import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! C30R Lemma angle: the trace-free gain, the logarithmic inequality,
and the actual dimension-three interior maximum contradiction. The
differentiated hypersurface and ambient curvature estimates supply the
pointwise inputs to these exact inequalities. -/
namespace EMClassification.Tod4

theorem maximal_three_principal_trace_lower (a b c : ℝ) (h : a+b+c=0) :
    (3/2)*a^2 ≤ a^2+b^2+c^2 := by
  have hc : c = -a-b := by linarith
  rw [hc]
  nlinarith [sq_nonneg (a + 2*b)]

theorem angle_log_laplacian (Q v C₁ C₂ grad lap : ℝ) (hgn : 0 ≤ grad)
    (hgrad : grad ≤ (7/10)*Q + C₁*v^2)
    (hlap : (19/20)*Q - C₂*v^2 - grad ≤ lap)
    (hC₁ : 0 ≤ C₁) :
    (1/4)*grad - (C₂+2*C₁)*v^2 ≤ lap := by
  have hm := mul_nonneg hC₁ (sq_nonneg v)
  linarith only [hgrad, hlap, hm, hgn]

/-- The lemma's coefficient: the remaining high-angle interior region
must pay the precise positive μ²/4−μ term. -/
theorem weighted_angle_scaled_cap (μ σ B α v C gσ gη lσ lη : ℝ)
    (hμ : 0 ≤ μ) (hσ : 0 < σ) (hσB : σ ≤ B) (hC : 0 ≤ C)
    (hgσ : gσ = α^2*(v^2-1)) (hcrit : σ^2*gη = μ^2*gσ)
    (hσlap : -(C*v^2) ≤ lσ) (hηlap : (1/4)*gη - C*v^2 ≤ lη)
    (hmax : σ^2*lη + μ*σ*lσ - μ*gσ ≤ 0) :
    (μ^2/4-μ)*α^2*(v^2-1) ≤ C*v^2*(B^2+μ*B) := by
  have hs2 : 0 ≤ σ^2 := sq_nonneg _
  have hmus : 0 ≤ μ*σ := mul_nonneg hμ hσ.le
  have hη := mul_le_mul_of_nonneg_left hηlap hs2
  have hl := mul_le_mul_of_nonneg_left hσlap hmus
  have hbase : (μ^2/4-μ)*gσ ≤ C*v^2*(σ^2+μ*σ) := by
    linear_combination (norm := ring_nf) hmax + hη + hl - (1/4)*hcrit
    exact le_rfl
  have hsq : σ^2 ≤ B^2 := by
    have hprod : 0 ≤ (B-σ)*(B+σ) :=
      mul_nonneg (sub_nonneg.mpr hσB) (by linarith only [hσ,hσB])
    nlinarith only [hprod]
  rw [mul_assoc, ← hgσ]
  calc
    _ ≤ C*v^2*(σ^2+μ*σ) := hbase
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add hsq (mul_le_mul_of_nonneg_left hσB hμ))
      (mul_nonneg hC (sq_nonneg v))

theorem weighted_angle_mu_existence (a₀ B C : ℝ) (ha : 0 < a₀)
    (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ μ : ℝ, 8 ≤ μ ∧ C*(B^2+B) < (3/32)*μ*a₀^2 := by
  have ha2 : 0 < a₀^2 := sq_pos_of_pos ha
  have hN : 0 ≤ C*(B^2+B) := mul_nonneg hC (add_nonneg (sq_nonneg B) hB)
  let μ := 8 + 32*(C*(B^2+B))/(3*a₀^2)
  refine ⟨μ, ?_, ?_⟩
  · exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) hN)
      (mul_nonneg (by norm_num) ha2.le))
  · have h : (3/32)*μ*a₀^2 = C*(B^2+B) + (3/4)*a₀^2 := by
      dsimp [μ]
      field_simp
      ring
    rw [h]
    linarith only [ha2]

theorem weighted_angle_no_large_interior (μ a₀ B α v C : ℝ)
    (hμ : 8 ≤ μ) (ha : 0 < a₀) (hα : a₀ ≤ α) (hC : 0 ≤ C)
    (hchoose : C*(B^2+B) < (3/32)*μ*a₀^2)
    (hcap : (μ^2/4-μ)*α^2*(v^2-1) ≤ C*v^2*(B^2+μ*B)) :
    v ≤ 2 := by
  by_contra! hv
  have hμp : 0 < μ := by linarith only [hμ]
  have hvp : 0 < v^2 := sq_pos_of_pos (by linarith only [hv])
  have hμ8 : μ^2/8 ≤ μ^2/4-μ := by
    have ht := mul_nonneg (sub_nonneg.mpr hμ) hμp.le
    nlinarith only [ht]
  have hαs : a₀^2 ≤ α^2 := by
    have ht := mul_nonneg (sub_nonneg.mpr hα) (by linarith only [ha,hα] : 0 ≤ α+a₀)
    nlinarith only [ht]
  have hv3 : (3/4)*v^2 ≤ v^2-1 := by
    have ht := mul_nonneg (by linarith only [hv] : 0 ≤ v-2) (by linarith only [hv] : 0 ≤ v+2)
    nlinarith only [ht]
  have h₁ : (3/32)*μ^2*a₀^2*v^2 ≤ (μ^2/4-μ)*α^2*(v^2-1) := by
    calc
      _ = (μ^2/8)*a₀^2*((3/4)*v^2) := by ring
      _ ≤ (μ^2/4-μ)*α^2*((3/4)*v^2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hμ8 hαs (sq_nonneg a₀) ((div_nonneg (sq_nonneg μ) (by norm_num)).trans hμ8))
          (mul_nonneg (by norm_num) hvp.le)
      _ ≤ _ := mul_le_mul_of_nonneg_left hv3
        (mul_nonneg ((div_nonneg (sq_nonneg μ) (by norm_num)).trans hμ8) (sq_nonneg α))
  have h₃ : B^2+μ*B ≤ μ*(B^2+B) := by
    have ht := mul_nonneg (by linarith only [hμ] : 0 ≤ μ-1) (sq_nonneg B)
    nlinarith only [ht]
  have h₂ : C*v^2*(B^2+μ*B) < (3/32)*μ^2*a₀^2*v^2 := by
    calc
      _ ≤ C*v^2*(μ*(B^2+B)) := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hC hvp.le)
      _ = (C*(B^2+B))*(μ*v^2) := by ring
      _ < ((3/32)*μ*a₀^2)*(μ*v^2) := mul_lt_mul_of_pos_right hchoose (mul_pos hμp hvp)
      _ = _ := by ring
  exact (not_lt_of_ge (h₁.trans hcap)) h₂

end EMClassification.Tod4

#print axioms EMClassification.Tod4.maximal_three_principal_trace_lower
#print axioms EMClassification.Tod4.angle_log_laplacian
#print axioms EMClassification.Tod4.weighted_angle_scaled_cap
#print axioms EMClassification.Tod4.weighted_angle_mu_existence
#print axioms EMClassification.Tod4.weighted_angle_no_large_interior
