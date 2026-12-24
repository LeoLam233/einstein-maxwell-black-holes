import C30RTod5TheActualInnerAndOuterSwitchRadiiAreExactlyUnroundedOnBothPagesWithTheirTrueSignedRadialDerivativeR3

namespace EMClassification.Tod4
open Set Filter Function
open Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section

variable {M U T E I:Type*} [TopologicalSpace M] [TopologicalSpace U]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
  [NormedAddCommGroup E][NormedSpace ℝ E][Fintype I]
  {H:ClassificationInput (M:=M) (S:=U)}
  {K:Set (C30RBase H)}{d:K→ℝ}{A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
  {L:(ℝ×E)≃L[ℝ]SpaceModel}{R:C30RTod5ActualSameTruncationShellRoster A L I}{S:Set ℝ}

/-- At a true inner shoulder the already installed cap's rounded
coefficient radius coincides with its physical unrounded radius.
The compensated velocity uses the radius in the actual writer. -/
theorem c30rTod5_the_original_extreme_shoulder_drift_is_its_two_native_motion_columns_with_the_same_actual_unrounded_radius
    (F:C30RTod5OriginalAngularCapSeed R S)(j:T)(s:ℝ)(y:SpaceModel)(ε g:ℝ)(ep:0<ε)(gp:0<g)
    (kind:F.kind (R.label j)=.degenerate)(unit:F.timeUnits (R.label j)=1)
    (gap:F.gapUnits (R.label j)=g)(scale:F.scale (R.label j)=ε):
    let r:=c30rTod5NativeSignedAffineRadius false ε g (L.symm y).1
    ε/2≤r→F.producesIntrinsicCaps.drift j (s,y)=F.Y j (s,(L.symm y).2)+r • F.W j (s,(L.symm y).2):=by
  intro r lower
  have repr:c30rTod5ActualRoundedRadiusOfExistingCap F j y=c30rTod5PhysicalRoundedEndRadius ε r:=by
    unfold c30rTod5ActualRoundedRadiusOfExistingCap
    dsimp only
    rw [gap,scale,kind]
    change c30rTod5PhysicalRoundedEndRadius ε (ε/4+|(L.symm y).1/g|)=_
    rw [abs_div,abs_of_pos gp]
    rfl
  have r₁:7*ε/16≤r:=by linarith only [lower,ep]
  have exactR:c30rTod5PhysicalRoundedEndRadius ε r=r:=
    (c30rTod5_the_actual_signed_radial_band_has_a_single_smooth_positive_plateau_with_its_old_native_units ε ep).2.2.1 _ r₁
  have actual:=(c30rTod5_the_generated_cap_coefficients_are_read_in_its_already_written_original_units F j s y).2.2.2
  rw [actual,kind,unit,repr,exactR,one_smul]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_extreme_shoulder_drift_is_its_two_native_motion_columns_with_the_same_actual_unrounded_radius
