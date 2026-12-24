import TOD4_GRAPH_FACE_ACTUAL_RINDLER_RADIAL_JET_R2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The same normal-plane coordinates have a uniform strict
wedge margin from the bounded physical boost. Regraphing keeps
the actual radial parameter and gives the same zero face trace. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

theorem actualGraph_face_same_Rindler_normal_plane_identity
    (κ r : ℝ) (t : ℝ→ℝ) :
    (actualGraphFaceRadialCoordinate κ t r)^2-(actualGraphFaceTimeCoordinate κ t r)^2=r^2 := by
  unfold actualGraphFaceRadialCoordinate actualGraphFaceTimeCoordinate
  calc
    _ = r^2*(Real.cosh (κ*t r)^2-Real.sinh (κ*t r)^2) := by ring
    _ = _ := by rw [Real.cosh_sq_sub_sinh_sq,mul_one]

theorem actualGraph_face_same_regular_height_uniform_wedge_margin
    (x w r C : ℝ) (r₀ : 0≤r) (X : r≤x) (C₁ : 1≤C)
    (bound : x≤C*r) (same : x^2-w^2=r^2) :
    let q := Real.sqrt (1-(C⁻¹)^2)
    0≤q ∧ q<1 ∧ |w|≤q*x := by
  intro q
  have C₀ : 0<C := by linarith only [C₁]
  have I : 0<C⁻¹ := inv_pos.mpr C₀
  have I₁ : C⁻¹≤1 := (inv_le_one₀ C₀).mpr C₁
  have q₀ : 0≤q := Real.sqrt_nonneg _
  have Q : q^2=1-(C⁻¹)^2 := by
    dsimp only [q]
    exact Real.sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ I.le zero_le_one).mpr I₁ |>.trans_eq (by norm_num)))
  have q₁ : q<1 := by
    apply (sq_lt_sq₀ q₀ zero_le_one).mp
    rw [Q]
    nlinarith only [sq_pos_of_pos I]
  refine ⟨q₀,q₁,?_⟩
  have x₀ : 0≤x := r₀.trans X
  have K : C⁻¹*x≤r := by
    have k := mul_le_mul_of_nonneg_left bound I.le
    rw [←mul_assoc,inv_mul_cancel₀ C₀.ne',one_mul] at k
    exact k
  have K₂ := (sq_le_sq₀ (mul_nonneg I.le x₀) r₀).mpr K
  apply (sq_le_sq₀ (abs_nonneg w) (mul_nonneg q₀ x₀)).mp
  rw [sq_abs,mul_pow,Q]
  nlinarith only [same,K₂,mul_pow C⁻¹ x 2]

theorem actualGraph_face_same_regraph_continuous_zero_trace
    (w : ℝ→ℝ) (h q : ℝ) (H : 0<h) (_q₀ : 0≤q)
    (margin : ∀ x∈Ioo (0:ℝ) h,|w x|≤q*x) :
    Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have L : Tendsto (fun x : ℝ=>q*x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have l : ContinuousAt (fun x : ℝ=>q*x) (0:ℝ) := continuousAt_const.mul continuousAt_id
    simpa only [mul_zero] using (l.continuousWithinAt : ContinuousWithinAt (fun x : ℝ=>q*x) (Ioi 0) (0:ℝ)).tendsto
  have NE : ∀ᶠ x in 𝓝[>] (0:ℝ),x∈Ioo (0:ℝ) h := by
    filter_upwards [self_mem_nhdsWithin,(nhdsWithin_le_nhds (Iio_mem_nhds H))] with x a b
    exact ⟨a,b⟩
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _))
      (NE.mono (fun x X=>by rw [Real.norm_eq_abs];exact margin x X)) L)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_face_same_Rindler_normal_plane_identity
#print axioms EMClassification.Tod4.actualGraph_face_same_regular_height_uniform_wedge_margin
#print axioms EMClassification.Tod4.actualGraph_face_same_regraph_continuous_zero_trace
