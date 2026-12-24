import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_TWO_WAY_FILLED_PHYSICAL_PATHS_PAY_ONE_NORMALIZED_HEIGHT_BOUND_OVER_THE_ENTIRE_SHIFT_HOMOTOPY_R4

namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff Manifold
noncomputable section

/-- One genuine timelike co-rotating clock plus bounded actual spatial
radial slots pays for both radial signs, on the same physical
coefficients. The single time cost is independent of the radial span. -/
theorem c30rLead14_same_corotating_ADM_block_pays_both_radial_signs_with_scale_invariant_clock
    (δ M : ℝ) (δ0 : 0<δ) (M0 : 0≤M) :
    let k := 1+2*M/δ
    0<k ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (A : ℝ) (h : E→L[ℝ]E→L[ℝ]ℝ) (Z V W : E),
      filledADMShiftPair A h Z 1 (1,V) (1,V)≤ -δ →
      |h (V+Z) W+h W (V+Z)|≤M → h W W≤M →
      ∀ d : ℝ,|d|≤1 →
      filledADMShiftPair A h Z 1 (k,k • V+d • W) (k,k • V+d • W)<0 := by
  intro k
  have k1 : 1≤k := by
    dsimp only [k]
    have p : 0≤2*M/δ := by positivity
    linarith only [p]
  have k0 : 0<k := zero_lt_one.trans_le k1
  have kEq : δ*k=δ+2*M := by
    dsimp only [k]
    field_simp [δ0.ne'] <;> ring
  have kD : 2*M+δ≤δ*k := by rw [kEq]; linarith
  refine ⟨k0,?_⟩
  intro E _ _ A h Z V W D C R d d1
  let X := V+Z
  let c := h X W+h W X
  have cprice : d*c≤M := by
    calc
      _≤|d*c| := le_abs_self _
      _ = |d| * |c| := abs_mul _ _
      _≤1*M := mul_le_mul d1 C (abs_nonneg _) zero_le_one
      _=_ := one_mul _
  have sprice : d^2≤1 := by
    have z := (sq_le_sq₀ (abs_nonneg d) (show (0:ℝ)≤1 from zero_le_one)).mpr d1
    simpa only [sq_abs,one_pow] using z
  have rprice : d^2*h W W≤M := by
    exact (mul_le_mul_of_nonneg_left R (sq_nonneg d)).trans
      (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right sprice M0))
  have E : filledADMShiftPair A h Z 1 (k,k • V+d • W) (k,k • V+d • W)=
      k^2*filledADMShiftPair A h Z 1 (1,V) (1,V)+k*(d*c)+d^2*h W W := by
    have eq : k • V+d • W+k • Z=k • X+d • W := by
      dsimp only [X]
      rw [smul_add,add_right_comm]
    simp only [filledADMShiftPair,one_mul,eq,one_smul,map_add,add_apply,map_smul,smul_apply,
      smul_eq_mul,c,X]
    ring
  have main := mul_le_mul_of_nonneg_left D (sq_nonneg k)
  have cross := mul_le_mul_of_nonneg_left cprice k0.le
  have hk := mul_le_mul_of_nonneg_right kD k0.le
  have hm := mul_le_mul_of_nonneg_left k1 M0
  rw [E]
  nlinarith only [main,cross,hk,hm,rprice,mul_pos δ0 k0]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_same_corotating_ADM_block_pays_both_radial_signs_with_scale_invariant_clock
