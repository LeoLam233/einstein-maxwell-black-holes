import TOD6_HORIZON_CENTERED_PHYSICAL_CUBE_BALLS_R2
import Mathlib.MeasureTheory.Measure.OpenPos

open Set Filter Function MeasureTheory Metric
open scoped Topology ENNReal
namespace EMClassification
open Tod3.SpinCompactness
noncomputable section

/-- A positive value at any point of the true inner ball creates
a strictly positive physical phase fraction in the same cube. -/
theorem horizon_moser_positive_phase_of_point_in_cube
    (v : SpaceModel → ℝ) (hv : Continuous v) {h : ℝ} (hh : 0 < h)
    {x : SpaceModel} (hx : x ∈ ball (0:SpaceModel) (h/2)) (hvx : 0 < v x) :
    let K := horizonCenteredPhysicalCube h
    let μ := (volume : Measure SpaceModel).restrict K
    ∃ m > 0, ∃ σ > 0, ∃ Q : Set SpaceModel,
      σ*(μ univ).toReal ≤ (μ Q).toReal ∧
      (∀ᵐ y ∂(μ.restrict Q), m ≤ v y) := by
  dsimp only
  let K := horizonCenteredPhysicalCube h
  let μ := (volume : Measure SpaceModel).restrict K
  let m := v x/2
  let Q := v ⁻¹' Ici m
  let O := v ⁻¹' Ioi m ∩ ball (0:SpaceModel) (h/2)
  have hm : 0 < m := half_pos hvx
  have hmx : m < v x := half_lt_self hvx
  have hxO : x ∈ O := ⟨hmx,hx⟩
  have hOm : IsOpen O := (isOpen_Ioi.preimage hv).inter isOpen_ball
  have hQm : MeasurableSet Q := measurableSet_Ici.preimage hv.measurable
  have hOK : O ⊆ K := fun _ hy => (horizon_centered_physical_cube_ball_bounds hh).1 hy.2
  have hOQ : O ⊆ Q := by
    intro y hy
    change m ≤ v y
    exact (show m < v y from hy.1).le
  have hμO₀ : 0 < (volume : Measure SpaceModel) O := hOm.measure_pos volume ⟨x,hxO⟩
  have hμO : 0 < μ O := by
    rw [Measure.restrict_apply hOm.measurableSet,inter_eq_left.mpr hOK]
    exact hμO₀
  have hμQ : 0 < μ Q := hμO.trans_le (measure_mono hOQ)
  have hμU : 0 < μ univ := hμQ.trans_le (measure_mono (subset_univ Q))
  have hFin : μ univ < ∞ := by
    change ((volume : Measure SpaceModel).restrict K) univ < ∞
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (horizon_centered_physical_cube_ball_bounds hh).2).trans_lt
      ((isCompact_closedBall _ _).measure_lt_top)
  have hRealQ : 0 < (μ Q).toReal := ENNReal.toReal_pos hμQ.ne'
    ((measure_mono (subset_univ Q)).trans_lt hFin).ne
  have hRealU : 0 < (μ univ).toReal := ENNReal.toReal_pos hμU.ne' hFin.ne
  let σ := (μ Q).toReal/(μ univ).toReal
  have hσ : 0 < σ := div_pos hRealQ hRealU
  refine ⟨m,hm,σ,hσ,Q,?_,?_⟩
  · exact (div_mul_cancel₀ _ hRealU.ne').le
  · exact ae_restrict_mem hQm

end
end EMClassification
#print axioms EMClassification.horizon_moser_positive_phase_of_point_in_cube