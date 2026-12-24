import TOD6_HORIZON_ACTUAL_CORNER_FORWARD_CONE_LOCAL_HESSIAN
import TOD6_HORIZON_ACTUAL_CORNER_UNIFORM_MOVING_CONE_OPENING
import TOD6_HORIZON_ACTUAL_CORNER_FIXED_TARGET_RAYS_R2

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Every sufficiently short fixed common-cone endpoint is joined to
all sufficiently late original positive-gap points by true positive
segments. The endpoint is literally the same point for different
approaching sequences. -/
theorem horizon_actual_corner_all_uniform_opening_endpoints_positive_segments
    (d : SpaceModel → ℝ) (hD : Continuous d) (d₀ : d 0 = 0)
    (x : ℕ → SpaceModel) (hx : Tendsto x atTop (𝓝 0))
    (hPos : ∀ j, 0 < d (x j))
    (P : SpaceModel →L[ℝ] ℝ)
    (hP : Tendsto (fun j => fderiv ℝ d (x j)) atTop (𝓝 P))
    (m : ℝ) (hm : 0 < m)
    (R C : ℝ) (hR : 0 < R) (hC : 0 ≤ C)
    (hSmooth : ∀ y ∈ ball (0:SpaceModel) R, 0 < d y → ContDiffAt ℝ (1+1) d y)
    (hH : ∀ y ∈ ball (0:SpaceModel) R, 0 < d y →
      ‖fderiv ℝ (fderiv ℝ d) y‖ ≤ C*(d y+‖fderiv ℝ d y‖)) :
    ∃ δ > (0:ℝ), ∀ (e : SpaceModel), ‖e‖ = 1 → m ≤ P e →
      ∀ s ∈ Ioo 0 δ, ∀ᶠ j in atTop,
      ∃ w : SpaceModel, ∃ l : ℝ, 0 < l ∧ l ≤ 2*s ∧ ‖w‖ = 1 ∧
        x j+l • w = s • e ∧ ∀ t ∈ Icc (0:ℝ) l, x j+t • w ∈ ball 0 R ∧ 0 < d (x j+t • w) := by
  let θ := m/(2*(‖P‖+1))
  have hθ : 0 < θ := div_pos hm (by positivity)
  let δ := min (R/4) (min (1/(8*(C+1))) (θ/(16*(C+1))))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨δ,hδ,?_⟩
  intro e he hDir s hs
  obtain ⟨hl,hw,hGeom⟩ := horizon_corner_actual_fixed_target_rays_from_approaching_origins x hx e he s hs.1
  let l := fun j => ‖s • e - x j‖
  let w := fun j => (l j)⁻¹ • (s • e - x j)
  have hl' : ∀ᶠ j in atTop, l j < 2*s := hl.eventually (Iio_mem_nhds (by linarith only [hs.1]))
  have hBase : ∀ᶠ j in atTop, ‖x j‖ < R/2 := by
    have hh := hx.norm
    rw [norm_zero] at hh
    exact hh.eventually (Iio_mem_nhds (half_pos hR))
  have hP₀ : P ≠ 0 := by intro h; rw [h,zero_apply] at hDir; exact (not_le_of_gt hm) hDir
  have hPpos := norm_pos_iff.mpr hP₀
  have hDom : ∀ᶠ j in atTop, d (x j) ≤ ‖fderiv ℝ d (x j)‖ := by
    have hD0 : Tendsto (fun j => d (x j)) atTop (𝓝 0) := d₀ ▸ hD.continuousAt.tendsto.comp hx
    filter_upwards [hD0.eventually (Iio_mem_nhds (half_pos hPpos)),
      hP.norm.eventually (Ioi_mem_nhds (half_lt_self hPpos))] with j hd hN
    exact (hd.trans hN).le
  have hCone : ∀ᶠ j in atTop, θ*‖fderiv ℝ d (x j)‖ ≤ fderiv ℝ d (x j) (w j) := by
    have hEval : Tendsto (fun j => fderiv ℝ d (x j) (w j)) atTop (𝓝 (P e)) :=
      (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp (hP.prodMk_nhds hw)
    have hNorm : ∀ᶠ j in atTop, ‖fderiv ℝ d (x j)‖ < ‖P‖+1 :=
      hP.norm.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))
    filter_upwards [hEval.eventually (Ioi_mem_nhds (show m/2 < P e from (half_lt_self hm).trans_le hDir)),
      hNorm] with j hj hnj
    have hEq : θ*(‖P‖+1) = m/2 := by
      dsimp [θ]
      field_simp [show ‖P‖+1 ≠ 0 by positivity]
    exact ((mul_le_mul_of_nonneg_left hnj.le hθ.le).trans_eq hEq).trans hj.le
  filter_upwards [hGeom,hl',hBase,hDom,hCone] with j hGeo hLen hBase' hDom' hCone'
  obtain ⟨hLen₀,hUnit,hEnd⟩ := hGeo
  have hlδ : l j ≤ 2*s := hLen.le
  have hSR : s < R/4 := hs.2.trans_le (min_le_left ..)
  have hS₁ : s < 1/(8*(C+1)) := hs.2.trans_le ((min_le_right _ _).trans (min_le_left ..))
  have hS₂ : s < θ/(16*(C+1)) := hs.2.trans_le ((min_le_right _ _).trans (min_le_right ..))
  have hRoom (t : ℝ) (ht : t ∈ Icc (0:ℝ) (l j)) : x j+t • w j ∈ ball 0 R := by
    apply mem_ball_zero_iff.mpr
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,hUnit,mul_one]
    linarith only [hBase',ht.2,hlδ,hSR]
  have hShort : 2*(1+C)*l j ≤ 1 := by
    have H := (lt_div_iff₀ (by positivity : 0 < 8*(C+1))).mp hS₁
    have h₁ := mul_le_mul_of_nonneg_left hlδ (show 0 ≤ 2*(1+C) by positivity)
    nlinarith only [H,h₁]
  have hAngle : 8*C*l j ≤ θ := by
    have H := (lt_div_iff₀ (by positivity : 0 < 16*(C+1))).mp hS₂
    have h₁ := mul_le_mul_of_nonneg_left hlδ (mul_nonneg (by norm_num : 0 ≤ (8:ℝ)) hC)
    nlinarith only [H,h₁,hs.1]
  have hTrue := horizon_actual_corner_forward_local_ray_stays_positive d (x j) (w j)
    (l j) θ C hD (hPos j) hC hθ hDom' hUnit hCone' hShort hAngle (ball 0 R) hRoom hSmooth hH
  exact ⟨w j,l j,hLen₀,hlδ,hUnit,hEnd,fun t ht => ⟨hRoom t ht,hTrue t ht⟩⟩

end
end EMClassification
#print axioms EMClassification.horizon_actual_corner_all_uniform_opening_endpoints_positive_segments