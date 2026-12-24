import TOD6_HORIZON_PHYSICAL_CUBE_MEAN_R2
import TOD6_HORIZON_POINCARE_LIMIT_SAME_MEASURE_R3
import TOD6_HORIZON_WEAK_DIVERGENCE_ACCEPTS_LIPSCHITZ_R2
import TOD6_HORIZON_SCALED_MOLLIFICATION_VALUE_LIMIT

open Set Filter Function MeasureTheory
open scoped Topology BigOperators
namespace EMClassification
open Tod3.SpinCompactness
noncomputable section

/-- Same-cube Poincaré for the genuine bounded Lipschitz test, using
only its own Euclidean derivative and the verified rescaled mollifier. -/
theorem horizon_rough_poincare_same_physical_cube
    (a c e h : ℝ) (hh : 0 < h) (u : SpaceModel → ℝ) (C : NNReal)
    (hu : LipschitzWith C u) {B : ℝ} (hB : 0 ≤ B) (huB : ∀ x, |u x| ≤ B) :
    let Q := cubeCell a c e h
    let μ := (volume : Measure SpaceModel).restrict (actualSpaceCubeEquiv ⁻¹' Q)
    let m := h⁻¹^3 * (∫ x, u x ∂μ)
    (∫ x, (u x-m)^2 ∂μ) ≤ (3/2)*h^2*
      (∑ i : Fin 3, ∫ x, ((fderiv ℝ u x) (horizonCubeAxis i))^2 ∂μ) := by
  let Q := actualSpaceCubeEquiv ⁻¹' cubeCell a c e h
  let μ := (volume : Measure SpaceModel).restrict Q
  obtain ⟨hV,hMean⟩ := horizon_physical_cube_volume_and_mean_bound a c e h hh
  let : IsFiniteMeasure μ := ⟨by rw [hV]; finiteness⟩
  let r := fun n : ℕ => ((n:ℝ)+1)⁻¹
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hN : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hN
  obtain ⟨hK,hKPos,hKc,hMass,hK₀⟩ := horizonUnitKernel_props
  let φ := fun n => horizonScaledMollification u horizonUnitKernel (r n)
  let D := fun n (i : Fin 3) x => fderiv ℝ (φ n) x (horizonCubeAxis i)
  let d := fun (i : Fin 3) x => fderiv ℝ u x (horizonCubeAxis i)
  have hSmooth (n : ℕ) : ContDiff ℝ 1 (φ n) :=
    (horizonScaledMollification_contDiff u horizonUnitKernel hu.continuous hK hKc (hr n).ne').of_le (by norm_num)
  have hVal (n : ℕ) (x : SpaceModel) : |φ n x| ≤ B :=
    horizonScaledMollification_uniform_value u horizonUnitKernel hu.continuous hK hKc.continuous
      hKPos hMass huB (r n) x
  have hBound (n : ℕ) (x : SpaceModel) : ‖fderiv ℝ (φ n) x‖ ≤ C :=
    horizonScaledMollification_fderiv_uniform u horizonUnitKernel hu hK hKc.continuous hKPos hMass (r n) x
  have hMeas (n : ℕ) (i : Fin 3) : AEStronglyMeasurable (D n i) μ :=
    (((hSmooth n).continuous_fderiv (by decide)).clm_apply continuous_const).aestronglyMeasurable
  have hLim (i : Fin 3) : ∀ᵐ x ∂μ, Tendsto (fun n => D n i x) atTop (𝓝 (d i x)) :=
    ae_restrict_of_ae (horizonScaledMollification_fderiv_ae_limit u horizonUnitKernel hu hK
      (hKc.of_le (by norm_num)) hMass (horizonCubeAxis i) zero_le_one
      (horizonUnitKernel_fderiv_props (horizonCubeAxis i)).2
      (horizonUnitKernel_fderiv_props (horizonCubeAxis i)).1 r hr hr₀)
  have hPoint (x : SpaceModel) : Tendsto (fun n => φ n x) atTop (𝓝 (u x)) :=
    horizonScaledMollification_tendsto_value u horizonUnitKernel hu hK hKc.continuous
      hKPos hMass hK₀ r (fun n => (hr n).le) hr₀ x
  let A := ∑ i : Fin 3, ‖horizonCubeAxis i‖
  have hAxis (i : Fin 3) : ‖horizonCubeAxis i‖ ≤ A :=
    Finset.single_le_sum (f := fun j => ‖horizonCubeAxis j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hD (n : ℕ) (i : Fin 3) (x : SpaceModel) : |D n i x| ≤ (C:ℝ)*A := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (φ n) x).le_opNorm _).trans
      (mul_le_mul (hBound n x) (hAxis i) (norm_nonneg _) C.property)
  apply horizon_poincare_limit_same_measure μ φ u D d
    (fun n => (hSmooth n).continuous.aestronglyMeasurable) hMeas
    (fun n => Eventually.of_forall (hVal n)) (fun n i => Eventually.of_forall (hD n i))
    (Eventually.of_forall hPoint) hLim
  · exact fun n => hMean (φ n) hB (Eventually.of_forall (hVal n))
  · exact fun n => horizon_smooth_poincare_same_physical_cube a c e h hh (φ n) (hSmooth n)

end
end EMClassification
#print axioms EMClassification.horizon_rough_poincare_same_physical_cube