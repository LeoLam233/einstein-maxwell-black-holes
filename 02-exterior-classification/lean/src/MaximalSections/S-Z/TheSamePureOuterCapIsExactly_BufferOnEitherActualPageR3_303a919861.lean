import C30RTod5TheActualWrittenOuterCapIsExactlyTheCartesianFlatModelPulledBackByItsOwnSignedPolarDifferentialR4
import C30RTod5TheActualThreeInstalledCapMetricsHaveTheSameLeadingNormalizedTimeRadiusAndScreenColumnsUsedForTheirPhysicalSwitchesR2

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
variable {M U T I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U][ChartedSpace SpaceModel U][IsManifold STModel ∞ M][IsManifold CutModel ∞ U][Fintype I]
  {H:ClassificationInput (M:=M) (S:=U)}
variable {K:Set (C30RBase H)}{d:K→ℝ}{A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T Ω}
  {L:(ℝ×Ω)≃L[ℝ]SpaceModel}{R:C30RTod5ActualSameTruncationShellRoster A L I}{S:Set ℝ}

/-- The outer cap already installed from the original harmonic
angle is exactly the Cartesian flat model in the same polar
differential on either physical signed page of the switch. -/
theorem c30rTod5_the_physical_outer_cap_has_the_same_exact_cartesian_flat_tangent_matrix_on_every_unrounded_buffer_point
    (P:C30RTod5OriginalAngularCapSeed R S)(j:T)(y:SpaceModel)
    (n:Ω→SpaceModel)(γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)
    (a g ε:ℝ)(gp:0<g)(εp:0<ε):
    let b:=(L.symm y).1
    let β:=(L.symm y).2
    let i:=R.label j
    let rad:=c30rTod5NativeSignedAffineRadius true ε g
    let f:=fun x:SpaceModel=>rad (L.symm x).1 • n (L.symm x).2
    let J:=c30rTod5TrueSignedPolarSpatialJacobian f y
    let E:=actualFillingStationaryBlock J
    let D:=fderiv ℝ (fun w:ℝ×Ω=>w.1 • n w.2) (rad b,β)
    (b≠0) → (rad b≤9*ε/4) →
    P.kind i=.asymptoticallyFlat→P.timeUnits i=a→P.gapUnits i=g→P.scale i=ε→
    P.γ j (1,β)=γ→
    DifferentiableAt ℝ n β→
    (∀u v:ℝ×Ω,inner ℝ (D u) (D v)=u.1*v.1+(rad b)^2*γ u.2 v.2)→
    DifferentiableAt ℝ f y ∧
      P.producesIntrinsicCaps.writtenModel j 1 y=
        E.transpose*c30rTod5ActualTimeSpatialBlock (-a^2) (1:Matrix Ix3 Ix3 ℝ)*E:=by
  intro b β i rad f J E D nz late kind time gap scale gr dn read
  let sg:ℝ:=if b<0 then -1 else 1
  let dr:=(-sg)/g
  have sx:HasDerivAt (fun v:ℝ=>|v|) sg b:=by
    rcases lt_or_gt_of_ne nz with neg|pos
    · have eq:(fun v:ℝ=>|v|)=ᶠ[𝓝 b] (fun v=>-v):=Filter.Eventually.mono (Iio_mem_nhds neg) (fun v h=>abs_of_neg h)
      simpa only [sg,if_pos neg,id_eq] using ((hasDerivAt_id b).neg).congr_of_eventuallyEq eq
    · have eq:(fun v:ℝ=>|v|)=ᶠ[𝓝 b] id:=Filter.Eventually.mono (Ioi_mem_nhds pos) (fun v h=>abs_of_pos h)
      simpa only [sg,if_neg pos.not_gt,id_eq] using (hasDerivAt_id b).congr_of_eventuallyEq eq
  have da:HasDerivAt rad dr b:=by
    change HasDerivAt (fun v:ℝ=>3*ε-|v|/g) ((-sg)/g) b
    have Z:HasDerivAt (fun _:ℝ=>3*ε) (0:ℝ) b:=hasDerivAt_const b _
    have out:HasDerivAt (fun v:ℝ=>3*ε-|v|/g) (0-sg/g) b:=Z.sub (sx.div_const g)
    simpa only [zero_sub,neg_div] using out
  have rb:c30rTod5NativeSignedRoundedRadius true ε g b=rad b:=
    (c30rTod5_actual_harmonic_outer_radius_has_its_exact_native_and_terminal_regions ε εp).2.2.1 _ late
  have sg₂:sg^2=1:=by unfold sg;split <;> norm_num
  have dd:dr^2=1/g^2:=by rw [show dr=(-sg)/g from rfl,div_pow,neg_sq,sg₂]
  have rr:c30rTod5ActualRoundedRadiusOfExistingCap P j y=rad b:=by
    have re:c30rTod5ActualRoundedRadiusOfExistingCap P j y=c30rTod5NativeSignedRoundedRadius true ε g b:=by
      simp only [c30rTod5ActualRoundedRadiusOfExistingCap, c30rTod5NativeSignedRoundedRadius,
        show P.kind (R.label j)=.asymptoticallyFlat from kind,show P.scale (R.label j)=ε from scale,
        show P.gapUnits (R.label j)=g from gap,abs_div,abs_of_pos gp,if_true,b]
    exact re.trans rb
  have pol :=
    c30rTod5_the_actual_outer_signed_polar_differential_pulls_back_the_cartesian_flat_model_to_its_exact_round_cap
      L n β (rad b) a g dr rad y dn rfl da dd γ read
  let G:=P.producesIntrinsicCaps
  have slots:=c30rTod5_the_generated_cap_coefficients_are_read_in_its_already_written_original_units P j 1 y
  have K:G.writtenModel j 1 y=c30rTod5ActualSignedTubeMatrix L (a^2) (1/g^2) (((rad b)^2) • γ) 0:=by
    change c30rTod5ActualSignedTubeMatrix L (G.timeWeight j (1,y)) (G.radialWeight j (1,y)) (G.screen j (1,y)) (G.drift j (1,y))=_
    rw [slots.1,slots.2.1,slots.2.2.1,slots.2.2.2]
    simp [show P.kind (R.label j)=.asymptoticallyFlat from kind,
      show P.timeUnits (R.label j)=a from time,show P.gapUnits (R.label j)=g from gap,
      c30rTod5TrueADMEndH,c30rTod5TrueADMEndQ,rr,show P.γ j (1,(L.symm y).2)=γ from gr] <;> norm_num
  exact ⟨pol.1,K.trans pol.2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_physical_outer_cap_has_the_same_exact_cartesian_flat_tangent_matrix_on_every_unrounded_buffer_point
