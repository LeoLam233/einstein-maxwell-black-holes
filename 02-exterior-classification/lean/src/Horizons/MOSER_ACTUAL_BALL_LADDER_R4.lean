import TOD6_HORIZON_SOBOLEV_THREE_R2
import MODEL_FOUNDATION_R3
import TOD6_HORIZON_MOSER_RADIUS_GEOMETRY_R2
import TOD6_HORIZON_CONTINUOUS_MOSER_READ_R2
import Mathlib.MeasureTheory.Measure.OpenPos

open Set Filter Function MeasureTheory Metric
open scoped Topology ENNReal
namespace EMClassification
noncomputable section

/-- Read the uniform Moser bound in the actual nested closed
Euclidean balls, then at each point of the true interior ball. -/
theorem horizon_moser_actual_ball_ladder
    {q C M : ℝ} (hq : 0 < q) (hC : 1 ≤ C/q^2) (hM : 0 < M) :
    ∃ L > 0, ∀ W : SpaceModel → ℝ, Continuous W →
      (∀ x, 1 ≤ W x) →
      (∀ r > 0, ∀ n : ℕ, IntegrableOn (fun x => W x^n) (closedBall (0:SpaceModel) r) volume) →
      (∫ x in closedBall (0:SpaceModel) (3*q/4), W x^2) ≤ M^2 →
      (∀ j, let n := 3^j
        let s := horizonMoserRadius q (j+1)
        let t := horizonMoserRadius q j
        let p := horizonMoserP j
        (∫ x in closedBall (0:SpaceModel) s, W x^(6*n)) ^ (3*p)⁻¹ ≤
          (C*p^4/(t-s)^2)^p⁻¹*(∫ x in closedBall (0:SpaceModel) t, W x^(2*n)) ^ p⁻¹) →
      ∀ x ∈ ball (0:SpaceModel) (q/2), W x ≤ L := by
  let Ω := closedBall (0:SpaceModel) (q/2)
  let μ := (volume : Measure SpaceModel).restrict Ω
  let : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  obtain ⟨L,hL,hLim⟩ := horizon_moser_iteration_uniform_bound μ hC hM
  refine ⟨L,hL,?_⟩
  intro W hW hW₁ hI hStart hStep
  let I := fun j : ℕ => ∫ x in closedBall (0:SpaceModel) (horizonMoserRadius q j), W x^horizonMoserNatP j
  let a := fun j => (I j) ^ (horizonMoserP j)⁻¹
  have hR (j : ℕ) : 0 < horizonMoserRadius q j :=
    (half_pos hq).trans (((horizon_moser_radius_geometry hq).2 j).1)
  have hP (j : ℕ) : 0 < horizonMoserP j := by unfold horizonMoserP; positivity
  have hPn (j : ℕ) : (horizonMoserNatP j : ℝ) = horizonMoserP j := by
    simp [horizonMoserNatP,horizonMoserP]
  have hW₀ (x : SpaceModel) : 0 ≤ W x := zero_le_one.trans (hW₁ x)
  have hIp (j : ℕ) : 0 < I j := by
    let K := closedBall (0:SpaceModel) (horizonMoserRadius q j)
    let ν := (volume : Measure SpaceModel).restrict K
    let : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
    have hC₀ : 0 < (∫ _ : SpaceModel, (1:ℝ) ∂ν) := by
      rw [integral_const,smul_eq_mul,mul_one]
      apply ENNReal.toReal_pos
      · rw [Measure.restrict_apply_univ]
        exact (measure_closedBall_pos volume 0 (hR j)).ne'
      · exact (measure_lt_top ν univ).ne
    have hJ : (∫ _ : SpaceModel, (1:ℝ) ∂ν) ≤ I j :=
      integral_mono (integrable_const _) (hI _ (hR j) _) (fun x => one_le_pow₀ (hW₁ x))
    exact hC₀.trans_le hJ
  have ha (j : ℕ) : 0 < a j := Real.rpow_pos_of_pos (hIp j) _
  have haPow (j : ℕ) : (a j)^horizonMoserNatP j = I j := by
    rw [← Real.rpow_natCast,show a j = _ from rfl,← Real.rpow_mul (hIp j).le,
      hPn,inv_mul_cancel₀ (hP j).ne',Real.rpow_one]
  have ha₀ : a 0 ≤ M := by
    have hI₀ : I 0 ≤ M^2 := by
      simpa only [I,horizonMoserNatP,Nat.pow_zero,Nat.mul_one,(horizon_moser_radius_geometry hq).1] using hStart
    have h : (a 0)^2 ≤ M^2 := by
      simpa only [horizonMoserNatP,Nat.pow_zero,Nat.mul_one] using (haPow 0).trans_le hI₀
    exact le_of_sq_le_sq h hM.le
  have haStep (j : ℕ) : a (j+1) ≤
      ((C/q^2)*(horizonMoserP j)^4/(horizonMoserGap j)^2) ^ (horizonMoserP j)⁻¹*a j := by
    have hPstep : horizonMoserP (j+1) = 3*horizonMoserP j := by
      unfold horizonMoserP
      rw [pow_succ]
      ring
    have hNstep : (2:ℕ)*3^(j+1) = 6*3^j := by
      rw [pow_succ]
      omega
    simpa only [a,I,hPstep,hNstep,horizonMoserNatP,horizon_moser_radius_price_scale hq] using hStep j
  have hIμ (j : ℕ) : Integrable (fun x => W x^horizonMoserNatP j) μ := hI _ (half_pos hq) _
  have hMom (j : ℕ) : (∫ x, W x^horizonMoserNatP j ∂μ) ≤ (a j)^horizonMoserNatP j := by
    rw [haPow]
    exact setIntegral_mono_set (hI _ (hR j) _) (Eventually.of_forall (fun x => pow_nonneg (hW₀ x) _))
      (Eventually.of_forall (fun _ hx => closedBall_subset_closedBall (((horizon_moser_radius_geometry hq).2 j).1.le) hx))
  have hEss := hLim W a hW.measurable (Eventually.of_forall hW₀) ha ha₀ haStep hIμ hMom
  intro x hx
  by_contra hn
  let m := (L+W x)/2
  have hm : L < m := by dsimp [m]; linarith only [lt_of_not_ge hn]
  have hmx : m < W x := by dsimp [m]; linarith only [lt_of_not_ge hn]
  let U := W ⁻¹' Ioi m ∩ ball (0:SpaceModel) (q/2)
  have hU : IsOpen U := (isOpen_Ioi.preimage hW).inter isOpen_ball
  have hxU : x ∈ U := ⟨hmx,hx⟩
  have hUm : (0:ℝ≥0∞) < (volume : Measure SpaceModel) U := hU.measure_pos volume ⟨x,hxU⟩
  have hUΩ : U ⊆ Ω := fun _ h => ball_subset_closedBall h.2
  have hEU : U ⊆ {y | m ≤ W y} := by
    intro y hy
    change m ≤ W y
    exact (show m < W y from hy.1).le
  have hNull : μ U = 0 := measure_mono_null hEU (hEss m hm)
  rw [Measure.restrict_apply hU.measurableSet,inter_eq_left.mpr hUΩ] at hNull
  exact hUm.ne' hNull

end
end EMClassification
#print axioms EMClassification.horizon_moser_actual_ball_ladder