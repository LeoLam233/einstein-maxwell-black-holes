import C30RSeatSpin.OriginalPhysicalTheSameClockFreeFourDimensionalLimitStaysLorentzianInTheActualFixedAlphaChartR5
import C30RSeatSpin.OriginalPhysicalTheSameMovingFixedAlphaFinalGraphSamplesItsOwnUniformOriginalSpacetimeFieldLimitsR2
import C30RSeatEndsTheActuallyMeasuredStaticTimeExtremeModelHasItsOwnNegativeDeterminantAndExactInverseClockColumnInTheNativeFourAxesR2

/-! Read the four signs needed by the fixed-alpha ambient limit directly
from the same original normalized near-horizon metric and its unchanged
ADM Ernst gauge. The limit of the true stationary field lies in the
physical positive angular plane. There is no independent Lorentzian
margin, charge, stationary denominator or real Ernst positivity input. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 C30RSeatEnds SpinClifford StationaryRicci ChartCovariance
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "W" => SpaceModel
local notation "Y" => (ℝ×ℝ)
local notation "e₀" => (((1:ℝ),0):Y)
local notation "e₁" => (((0:ℝ),1):Y)

set_option maxHeartbeats 1800000 in
theorem the_original_extreme_positive_screen_and_its_actual_ADM_real_Ernst_row_force_the_four_lorentzian_positive_gap_primitive_limit_prices
    (p : OriginalEndRankPrimitiveTuple)
    (γ : Y→L[ℝ]Y→L[ℝ]ℝ) (Γ r : ℝ) (gp : 0<Γ) (rp : 0<r)
    (drift T₀ : Y) (e m : ℝ)
    (γs : ∀u v,γ u v=γ v u) (γp : ∀u,u≠0→0<γ u u)
    (T : p.2.1=originalChargedFixedAlphaPhaseLinear (0,0,T₀))
    (g : ∀i j : Ix4,p.1 i j=actualNHDegenerateStaticTimeModel γ Γ r drift
      (originalLinearPhaseReading (eAxis i)) (originalLinearPhaseReading (eAxis j)))
    (u : p.2.2.re=(1+chartB (fun _=>p.1) 0 p.2.1 p.2.1+e^2+m^2)/2) :
    p.1.transpose=p.1 ∧ p.1.det<0 ∧ 1≤actualOriginalAmbientRankGap p ∧
      (1:ℝ)/2≤p.2.2.re ∧ p.2.2≠0 := by
  have sym : p.1.transpose=p.1 := by
    ext i j
    change p.1 j i=p.1 i j
    rw [g j i,g i j]
    unfold actualNHDegenerateStaticTimeModel
    rw [γs]
    ring
  have dγ : 0<originalSharpAngularGramDet γ := by
    have k := c30rTod5_the_actual_positive_angular_screen_has_its_true_nonzero_two_by_two_determinant γ γs γp
    rw [γs e₁ e₀] at k
    simpa only [originalSharpAngularGramDet,pow_two] using k
  have det : p.1.det<0 := by
    let M := fun i j : Ix4=>actualNHDegenerateStaticTimeModel γ Γ r drift
      (originalLinearPhaseReading (eAxis i)) (originalLinearPhaseReading (eAxis j))
    have eq : p.1=M := by ext i j; exact g i j
    rw [eq]
    exact (the_true_static_time_extreme_model_written_in_the_original_four_native_axes_has_its_actual_negative_determinant_and_exact_inverse_clock_square
      γ drift Γ r gp rp γs dγ).2.1
  have nn : 0≤chartB (fun _=>p.1) 0 p.2.1 p.2.1 := by
    obtain ⟨L,Y₀,Tz,_,_,_,positive⟩ :=
      (the_true_original_static_model_axis_receipt_pays_the_exact_same_model_bundle_for_the_fixed_alpha_cylinder_Gram
        (fun _=>p.1) 0 γ Γ r gp rp drift T₀ 1 one_ne_zero γs γp g).1
    change originalChargedFixedAlphaPhaseLinear (0,0,T₀)=L Y₀ at Tz
    rw [T,Tz]
    by_cases z : Y₀=0
    · simp [z]
    · exact (positive Y₀ z).le
  have floor : (1:ℝ)/2≤p.2.2.re := by linarith only [u,nn,sq_nonneg e,sq_nonneg m]
  refine ⟨sym,det,?_,floor,?_⟩
  · exact le_add_of_nonneg_right nn
  · intro h
    rw [h,Complex.zero_re] at floor
    norm_num at floor

#print axioms the_original_extreme_positive_screen_and_its_actual_ADM_real_Ernst_row_force_the_four_lorentzian_positive_gap_primitive_limit_prices
end
end EMClassification.Tod3.C30RSeatFlux
