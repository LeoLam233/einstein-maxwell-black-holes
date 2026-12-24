import TOD6_HORIZON_MOSER_ACTUAL_BALL_LADDER_R4
import TOD6_HORIZON_MOSER_POINTWISE_UNIFORM_LOG_R2
import TOD6_HORIZON_MOSER_ACTUAL_CUBE_INITIAL_SQUARE_R2
import TOD6_HORIZON_CENTERED_PHYSICAL_CUBE_BALLS_R2
import TOD6_HORIZON_LOCAL_LIPSCHITZ_GAP_EXTENSION_R2

open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
namespace EMClassification
open Tod3.SpinCompactness
noncomputable section

/-- Uniform log-gradient energy on the same starting cube and the
actual nested Moser moments imply pointwise positive phase. The
regularization is removed only after a single uniform bound. -/
theorem horizon_moser_actual_positive_from_cube_and_ball_moments
    (v : SpaceModel → ℝ) {Cv : NNReal} (hv : LipschitzWith Cv v)
    {B h m σ E C : ℝ} (hV : ∀ x, v x ∈ Icc 0 B)
    (hh : 0 < h) (hm : 0 < m) (hσ : 0 < σ) (hE : 0 ≤ E)
    {Q : Set SpaceModel} :
    let K := horizonCenteredPhysicalCube h
    let μ := (volume : Measure SpaceModel).restrict K
    let q := h/2
    1 ≤ C/q^2 →
    σ*(μ univ).toReal ≤ (μ Q).toReal →
    (∀ᵐ x ∂(μ.restrict Q), m ≤ v x) →
    (∀ τ > 0, let z := fun x => Real.log ((m+τ)/(v x+τ))
      (∫ x, ‖fderiv ℝ z x‖^2 ∂μ) ≤ E) →
    (∀ τ > 0, ∀ j, let z := fun x => Real.log ((m+τ)/(v x+τ))
      let W := fun x => 1+max 0 (z x)
      let n := 3^j
      let s := horizonMoserRadius q (j+1)
      let t := horizonMoserRadius q j
      let p := horizonMoserP j
      (∫ x in closedBall (0:SpaceModel) s, W x^(6*n)) ^ (3*p)⁻¹ ≤
        (C*p^4/(t-s)^2)^p⁻¹*(∫ x in closedBall (0:SpaceModel) t, W x^(2*n)) ^ p⁻¹) →
    ∃ a > 0, ∀ x ∈ ball (0 : SpaceModel) (h/4), a ≤ v x := by
  dsimp only
  intro hC hVol hPhase hGrad hStep
  let K := horizonCenteredPhysicalCube h
  let μ := (volume : Measure SpaceModel).restrict K
  let q := h/2
  have hq : 0 < q := by dsimp [q]; positivity
  let F := 2*(μ univ).toReal + 2*(2+2/σ)*((3/2)*h^2*(∑ i : Fin 3, ‖horizonCubeAxis i‖^2))*E
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let M := F+1
  have hM : 0 < M := by dsimp [M]; linarith
  obtain ⟨L,hL,hRead⟩ := horizon_moser_actual_ball_ladder hq hC hM
  refine ⟨Real.exp (-L)*m,mul_pos (Real.exp_pos _) hm,?_⟩
  intro x hx
  apply horizon_moser_pointwise_positive_from_uniform_log _ _ _ (hV x).1 hm
  intro τ hτ
  let z := fun x => Real.log ((m+τ)/(v x+τ))
  let W := fun x => 1+max 0 (z x)
  let τ' : NNReal := ⟨τ,hτ.le⟩
  have hτ' : 0 < τ' := hτ
  have hEq (y : SpaceModel) : z y = Real.log (m+τ)-Real.log (v y+τ) :=
    Real.log_div (add_pos hm hτ).ne' (add_pos_of_nonneg_of_pos (hV y).1 hτ).ne'
  have hz : LipschitzWith (τ'⁻¹*Cv) z := by
    rw [funext hEq]
    exact horizon_log_shift_lipschitz v hv (fun y => (hV y).1) m τ' hτ'
  have hPlus := horizon_positive_part_lipschitz z hz
  let D := |Real.log (m+τ)|+max |Real.log τ| |Real.log (B+τ)|
  have hD : 0 ≤ D := add_nonneg (abs_nonneg _) ((abs_nonneg _).trans (le_max_left _ _))
  have hZB (y : SpaceModel) : |z y| ≤ D := by
    rw [hEq]
    apply (abs_sub _ _).trans
    apply add_le_add le_rfl
    refine abs_le.mpr ⟨?_,?_⟩
    · calc
        _ ≤ -|Real.log τ| := neg_le_neg (le_max_left _ _)
        _ ≤ Real.log τ := neg_abs_le _
        _ ≤ Real.log (v y+τ) := Real.log_le_log hτ (le_add_of_nonneg_left (hV y).1)
    · exact (Real.log_le_log (add_pos_of_nonneg_of_pos (hV y).1 hτ)
        (add_le_add_left (hV y).2 _)).trans ((le_abs_self _).trans (le_max_right _ _))
  have hZ₀ : ∀ᵐ y ∂(μ.restrict Q), z y ≤ 0 := by
    filter_upwards [hPhase] with y hy
    rw [hEq]
    exact sub_nonpos.mpr (Real.log_le_log (add_pos hm hτ) (add_le_add_left hy _))
  have hInitial := horizon_moser_actual_cube_initial_square (-h/2) (-h/2) (-h/2) h hh z
    hz hPlus hD hZB hσ Q hVol hZ₀ (hGrad τ hτ)
  have hW := (horizon_positive_part_weight_lipschitz z hz).continuous
  have hOn : IntegrableOn (fun y => W y^2) K volume :=
    ((hW.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall (0:SpaceModel) h)).mono_set
      (horizon_centered_physical_cube_ball_bounds hh).2
  have hIncl : closedBall (0 : SpaceModel) (3*q/4) ⊆ K :=
    (closedBall_subset_ball (show 3*q/4 < h/2 by dsimp [q]; linarith)).trans
      (horizon_centered_physical_cube_ball_bounds hh).1
  have hStart : (∫ y in closedBall (0:SpaceModel) (3*q/4), W y^2) ≤ M^2 := by
    have hNonneg : ∀ᵐ y ∂μ, 0 ≤ W y^2 :=
      Eventually.of_forall (fun y => sq_nonneg _)
    have hC := setIntegral_mono_set hOn hNonneg (Eventually.of_forall (fun _ hx => hIncl hx))
    change (∫ y in K, W y^2) ≤ F at hInitial
    exact hC.trans (hInitial.trans (by dsimp [M]; nlinarith only [hF,sq_nonneg F]))
  have hIx : x ∈ ball (0:SpaceModel) (q/2) := by
    simpa only [show q/2 = h/4 by dsimp [q]; ring] using hx
  have hBound := hRead W hW (fun _ => le_add_of_nonneg_right (le_max_left _ _))
    (fun r _ n => (hW.pow n).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    hStart (hStep τ hτ) x hIx
  simpa only [W,hEq] using hBound

end
end EMClassification
#print axioms EMClassification.horizon_moser_actual_positive_from_cube_and_ball_moments