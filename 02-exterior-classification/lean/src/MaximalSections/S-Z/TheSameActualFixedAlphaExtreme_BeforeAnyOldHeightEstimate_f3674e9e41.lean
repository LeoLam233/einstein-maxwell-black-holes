import C30RTod5TheActualFixedAlphaExtremeCoordinatePullRetainsItsOwnFourLorentzSlotsAndTheSameInverseClock
import C30RTod5TheGenuineFixedAlphaZoomPaysTheStrictNegativeTimeSquareOfItsOwnOriginalExtremeMetricR2
import C30RTod5TheTrueWrittenAffineClockMeasuresItsExactInverseTimeEntryAndEveryActualComparisonMargin

namespace EMClassification.Tod4
open Set Function Matrix C30RSeatEnds
open Tod3.StationaryRicci Tod3.ChartCovariance Tod3.RestHarmonic
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {M C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]

/-- The same fixed-alpha physical chart pays the strict inverse clock
and the strict vertical time square, simultaneously. The raw conformal
metric determinant is not silently replaced by a model determinant. -/
theorem c30rTod5_the_actual_fixed_alpha_old_extreme_room_has_both_original_clock_and_vertical_gaps_in_its_true_metric
    (g:MetricField M)(J:ℝ→ℝ×C→M)(Γ:C→ℝ)(W:∀y:C,TangentSpace I₂ y)(Φ:C×ℝ→C)
    (i:C)(F:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)
    (zero:∀y,Φ (y,0)=y)(add:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (flow:∀y,IsMIntegralCurve (fun t=>Φ (y,t)) W)
    (ε m η:ℝ)(ep:0<ε)(mp:0<m)(hp:0<η)(z:E)(rp:0<axisRead 1 z):
    let a:=chartAt Ω i
    let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ (-1)
    let b:=Φ (a.symm (c30rTod5CanonicalTravelSlots z).2.2,-((c30rTod5CanonicalTravelSlots z).2.1 * (c30rTod5CanonicalTravelSlots z).1))
    let w:Ω:=mfderiv I₂ I₂ a b (W b)
    let x:=axisRead 1 z
    let Xε:=originalChargedScaledCorotatingEvent J i Γ Φ ε
    let X₁:=originalChargedScaledCorotatingEvent J i Γ Φ 1
    let q:=c30rTod5ActualExtremeWrittenDilation ε (Ψ z)
    let v:=mfderiv NativeSpaceTimeModel STModel X₁ q (originalSharpExtremeTimeMinusDriftTangent (ε*x) w)
    let Q:=restMassActualNativeSpacetimeTensorPull Xε g (Ψ z)
    let B:=restMassActualNativeSpacetimeTensorPull (Xε∘Ψ) g
    z∈c30rTod5OriginalFixedAlphaCoordinateRoom a Φ (-1) →
    Q.det<0 → (Q⁻¹) 0 0≤ -η →
    g (X₁ q) v v≤ -m*(ε*x)^2 →
    (B z).det<0 ∧ η≤graphActualClockSquare B (axisRead 0) z ∧
      B z 0 0≤ -m*x^2 ∧ chartB B z (eAxis 0) (eAxis 0)<0:=by
  intro a Ψ b w x Xε X₁ q v Q B hz qd qc old
  have as:ContMDiffOn I₂ I₂ ∞ a a.source:=contMDiffOn_chart (I:=I₂) (n:=∞) (x:=i)
  have bs:ContMDiffOn I₂ I₂ ∞ a.symm a.target:=contMDiffOn_chart_symm (I:=I₂) (n:=∞) (x:=i)
  obtain ⟨Du,_,con,_,qi⟩:=
    c30rTod5_the_original_fixed_alpha_pullback_preserves_its_genuine_native_inverse_time_margin
      g Xε a Φ (-1) F as bs zero add z hz (isUnit_iff_ne_zero.mpr qd.ne)
  let D:Matrix Ix4 Ix4 ℝ:=fun p j=>fderiv ℝ Ψ z (eAxis j) p
  have d:det (B z)=Q.det*D.det^2:=by
    change B z=D.transpose*Q*D at con
    rw [con,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    ring
  have da:(B z).det<0:=by
    rw [d]
    exact mul_neg_of_neg_of_pos qd (sq_pos_of_ne_zero (isUnit_iff_ne_zero.mp Du))
  have clock:η≤graphActualClockSquare B (axisRead 0) z:=by
    rw [c30rTod5_the_actual_affine_time_covector_has_exactly_the_negative_inverse_time_slot_of_its_written_physical_metric,qi]
    linarith only [qc]
  have slot:B z 0 0≤ -m*x^2:=
    c30rTod5_the_genuine_fixed_alpha_cylindrical_time_axis_pays_the_same_original_physical_timelike_square
      g J Γ W Φ i F zero add flow ε m ep mp z rp hz old
  have sp:chartB B z (eAxis 0) (eAxis 0)<0:=by
    rw [chartB_axes]
    exact slot.trans_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr mp) (sq_pos_of_pos rp))
  exact ⟨da,clock,slot,sp⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_fixed_alpha_old_extreme_room_has_both_original_clock_and_vertical_gaps_in_its_true_metric
