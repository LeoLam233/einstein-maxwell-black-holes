import TOD4_TOD5_S1_ACTUAL_ONE_SIDED_WEAK_HEIGHT_HAS_A_BOUNDED_REAL_EXTENSION_WITH_UNCHANGED_INWARD_CONORMAL_R2
import Mathlib.Analysis.Calculus.BumpFunction.Normed

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section

abbrev actualS1ClosedFlatVisibleScreen (k : Ix3) (p : SpaceModel) (R : ℝ) :
    Set SpaceModel :=
  closedBall p R ∩ {z | 0 ≤ z k}

theorem actualS1_inward_kernel_on_a_smaller_closed_patch_samples_only_the_true_open_corner_screen
    (k : Ix3) (p : SpaceModel) (r R ε : ℝ) (ε0 : 0 < ε)
    (room : r+2*ε*‖endUnitAxis k‖+ε < R) {x y : SpaceModel}
    (X : x ∈ actualS1ClosedFlatVisibleScreen k p r) (Y : ‖y‖ ≤ ε) :
    actualS1InwardCenter k ε x-y ∈ interior (actualS1ClosedFlatVisibleScreen k p R) := by
  let z := actualS1InwardCenter k ε x-y
  have A : 0 < z k :=
    ε0.trans_le (actualS1_actual_inward_kernel_samples_open_halfspace k ε ε0 x y X.2 Y)
  have E : z-x=(2*ε) • endUnitAxis k-y := by
    dsimp [z,actualS1InwardCenter]
    abel
  have B : dist z x ≤ 2*ε*‖endUnitAxis k‖+ε := by
    rw [dist_eq_norm,E]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2*ε)]
    exact add_le_add le_rfl Y
  have C : z ∈ ball p R := by
    have Xr : dist x p ≤ r := mem_closedBall.mp X.1
    apply mem_ball.mpr
    have D := (dist_triangle z x p).trans (add_le_add B Xr)
    linarith only [D,room]
  let V : Set SpaceModel := ball p R ∩ {w : SpaceModel | 0 < w k}
  have Vo : IsOpen V :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj k).continuous)
  have VS : V ⊆ actualS1ClosedFlatVisibleScreen k p R := by
    intro w W
    refine ⟨ball_subset_closedBall W.1,?_⟩
    change 0 ≤ w k
    exact (show 0 < w k from W.2).le
  exact interior_maximal VS Vo ⟨C,A⟩

set_option maxHeartbeats 2600000 in
/-- For arbitrary requested height accuracy, construct a concrete smooth
positive Lebesgue kernel and one true inward smoother on the full buffered
closed patch. The sampled weak derivatives are those of its original
weak height in the *open* physical screen, even at edge test points. -/
theorem actualS1_true_flat_corner_smoothing_pays_any_uniform_height_accuracy_and_the_same_interior_derivative
    (u : SpaceModel → ℝ) (k : Ix3) (p : SpaceModel) (r R M δ : ℝ)
    (rR : r < R) (M0 : 0 ≤ M) (δ0 : 0 < δ) {L : NNReal}
    (Lip : LipschitzOnWith L u (actualS1ClosedFlatVisibleScreen k p R))
    (bound : ∀ z ∈ actualS1ClosedFlatVisibleScreen k p R, |u z| ≤ M) :
    ∃ (ε : ℝ) (φ : ContDiffBump (0 : SpaceModel)) (U : SpaceModel → ℝ),
      0 < ε ∧ φ.rOut = ε ∧ EqOn U u (actualS1ClosedFlatVisibleScreen k p R) ∧
      let κ := φ.normed (volume : Measure SpaceModel)
      let w := actualS1InwardMollifiedHeight U κ k ε
      ContDiff ℝ ∞ w ∧
      ∀ x ∈ actualS1ClosedFlatVisibleScreen k p r,
        |w x-u x| < δ ∧
        (∀ᵐ y ∂(volume : Measure SpaceModel), κ y ≠ 0 →
          DifferentiableAt ℝ u (actualS1InwardCenter k ε x-y)) ∧
        Integrable (fun y : SpaceModel => κ y • fderiv ℝ u (actualS1InwardCenter k ε x-y)) ∧
        HasFDerivAt w (∫ y, κ y • fderiv ℝ u (actualS1InwardCenter k ε x-y)) x := by
  let A := 2*‖endUnitAxis k‖+1
  have A0 : 0 < A := by dsimp [A]; positivity
  let ε := min ((R-r)/(2*A)) (δ/(2*((L:ℝ)+1)*A))
  have ε0 : 0 < ε := lt_min (div_pos (sub_pos.mpr rR) (by positivity)) (div_pos δ0 (by positivity))
  have h1 : ε*(2*A) ≤ R-r := (le_div_iff₀ (by positivity : 0 < 2*A)).1 (min_le_left _ _)
  have h2 : ε*(2*((L : ℝ)+1)*A) ≤ δ :=
    (le_div_iff₀ (by positivity : 0 < 2*((L : ℝ)+1)*A)).1 (min_le_right _ _)
  have E : 0 < ε*A := mul_pos ε0 A0
  have room : r+2*ε*‖endUnitAxis k‖+ε < R := by
    dsimp [A] at E h1
    nlinarith only [E,h1]
  have price : (L : ℝ)*(2*ε*‖endUnitAxis k‖+ε) < δ := by
    have N : 0 ≤ (L : ℝ)*(ε*A) := mul_nonneg L.property E.le
    dsimp [A] at E h2 N
    nlinarith only [E,h2,N]
  let φ : ContDiffBump (0 : SpaceModel) := ⟨ε/2,ε,by positivity,by linarith⟩
  let κ := φ.normed (volume : Measure SpaceModel)
  have supp (y : SpaceModel) (Y : ε < ‖y‖) : κ y = 0 := by
    apply notMem_support.mp
    rw [show support κ = ball 0 φ.rOut from φ.support_normed_eq]
    intro Hy
    have H := mem_ball.mp Hy
    rw [dist_zero_right] at H
    exact (not_lt_of_ge Y.le) H
  obtain ⟨U,_,UE,US,UO⟩ :=
    actualS1_the_same_bounded_inward_mollifier_is_smooth_and_differentiates_the_unchanged_height
      u κ (actualS1ClosedFlatVisibleScreen k p R) k ε M ε0 M0 Lip bound
      φ.contDiff_normed φ.hasCompactSupport_normed (φ.nonneg_normed (μ:=volume))
      φ.integral_normed supp
  refine ⟨ε,φ,U,ε0,rfl,UE,US,?_⟩
  intro x X
  have XL : x ∈ actualS1ClosedFlatVisibleScreen k p R :=
    ⟨closedBall_subset_closedBall (by linarith : r ≤ R) X.1,X.2⟩
  obtain ⟨AE,I,D,H⟩ := UO x XL (fun _ Y =>
    actualS1_inward_kernel_on_a_smaller_closed_patch_samples_only_the_true_open_corner_screen
      k p r R ε ε0 room X Y)
  exact ⟨H.trans_lt price,AE,I,D⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualS1_inward_kernel_on_a_smaller_closed_patch_samples_only_the_true_open_corner_screen
#print axioms EMClassification.Tod4.actualS1_true_flat_corner_smoothing_pays_any_uniform_height_accuracy_and_the_same_interior_derivative
