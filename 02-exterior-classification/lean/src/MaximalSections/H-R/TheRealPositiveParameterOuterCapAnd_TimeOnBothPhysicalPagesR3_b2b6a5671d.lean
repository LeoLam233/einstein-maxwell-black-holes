import C30RTod5TheOneInstalledOuterFlatCapHasTheExactHarmonicCartesianGramInTheUnroundedPolarSwitchOfEitherPageR4
import C30RTod5TheInstalledFlatOuterSwitchUsesItsLiteralCartesianClockDirectionThroughItsOwnActualSignedPolarFrameR3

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

private theorem c30rTod5_flat_signed_tube_zero_shift_scales_exactly
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel) (t b h:ℝ) (γ:Ω→L[ℝ]Ω→L[ℝ]ℝ) :
    c30rTod5ActualSignedTubeMatrix L (h*t) (h*b) (h • γ) 0 =
      h • c30rTod5ActualSignedTubeMatrix L t b γ 0 := by
  have term:(fun i:Ix3=>(L (0,(0:Ω))) i)=(fun _=>0):=by
    funext i
    change (L (0:(ℝ×Ω))) i=0
    rw [map_zero]
    rfl
  have zero:rankTerm (fun _ : Ix4=>(0:ℝ)) actualFillingADMTimeCovector=0:=by
    ext i j
    simp [rankTerm_slot]
  have zr:actualFillingADMSpatialShift (fun _ : Ix3=>(0:ℝ))=(fun _ : Ix4=>0):=by
    funext i
    cases i using Fin.cases <;> rfl
  change actualFillingADMShiftMatrix _ (fun i:Ix3=>(L (0,(0:Ω))) i) 1 =
    h • actualFillingADMShiftMatrix _ (fun i:Ix3=>(L (0,(0:Ω))) i) 1
  rw [term]
  simp only [actualFillingADMShiftMatrix,actualRankMetric,actualRankA,zr,
    one_mul,div_one,zero_smul,zero_mul,one_smul,zero,add_zero,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [c30rTod5ActualTimeSpatialBlock,c30rTod5ActualSignedTubeSpatial,
      Matrix.smul_apply,_root_.smul_apply,smul_eq_mul] <;> ring

/-- The outer cap already installed from the original harmonic
angle is exactly the Cartesian flat model in the same polar
differential on either physical signed page of the switch. -/
theorem c30rTod5_the_true_installed_outer_cap_at_every_parameter_is_the_same_canonical_cartesian_model_in_its_unrounded_polar_frame
    (P:C30RTod5OriginalAngularCapSeed R S)(j:T)(s:ℝ)(y:SpaceModel)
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
    (g*ε≤|b|)→(|b|≤g*(2*ε))→
    P.kind i=.asymptoticallyFlat→P.timeUnits i=a→P.gapUnits i=g→P.scale i=ε→
    P.γ j (s,β)=γ→
    DifferentiableAt ℝ n β→
    (∀u v:ℝ×Ω,inner ℝ (D u) (D v)=u.1*v.1+(rad b)^2*γ u.2 v.2)→
    DifferentiableAt ℝ f y ∧
      P.producesIntrinsicCaps.writtenModel j s y=
        E.transpose*(c30rTod5TrueADMEndH s • c30rTod5ActualTimeSpatialBlock (-(a/c30rTod5TrueADMEndQ s)^2) (1:Matrix Ix3 Ix3 ℝ))*E:=by
  intro b β i rad f J E D lo hi kind time gap scale gr dn read
  let sg:ℝ:=if b<0 then -1 else 1
  let dr:=(-sg)/g
  obtain ⟨_,_,_,_,rb,da,_⟩:=
    c30rTod5_the_true_physical_switch_on_either_page_reads_the_unrounded_native_radius_and_its_actual_signed_derivative
      true ε g b εp gp lo hi
  have sg₂:sg^2=1:=by unfold sg;split <;> norm_num
  have dd:dr^2=1/g^2:=by rw [show dr=(-sg)/g from rfl,div_pow,neg_sq,sg₂]
  have rr:c30rTod5ActualRoundedRadiusOfExistingCap P j y=rad b:=by
    have re:c30rTod5ActualRoundedRadiusOfExistingCap P j y=c30rTod5NativeSignedRoundedRadius true ε g b:=by
      simp only [c30rTod5ActualRoundedRadiusOfExistingCap, c30rTod5NativeSignedRoundedRadius,
        show P.kind (R.label j)=.asymptoticallyFlat from kind,show P.scale (R.label j)=ε from scale,
        show P.gapUnits (R.label j)=g from gap,abs_div,abs_of_pos gp,if_true,b]
    exact re.trans rb
  let Hs := c30rTod5TrueADMEndH s
  let Qs := c30rTod5TrueADMEndQ s
  have pol :=
    c30rTod5_the_actual_outer_signed_polar_differential_pulls_back_the_cartesian_flat_model_to_its_exact_round_cap
      L n β (rad b) (a/Qs) g dr rad y dn rfl da dd γ read
  let G:=P.producesIntrinsicCaps
  have slots:=c30rTod5_the_generated_cap_coefficients_are_read_in_its_already_written_original_units P j s y
  have K:G.writtenModel j s y=c30rTod5ActualSignedTubeMatrix L
      (Hs*(a/Qs)^2) (Hs*(1/g^2)) (Hs • (((rad b)^2) • γ)) 0:=by
    change c30rTod5ActualSignedTubeMatrix L (G.timeWeight j (s,y)) (G.radialWeight j (s,y)) (G.screen j (s,y)) (G.drift j (s,y))=_
    rw [slots.1,slots.2.1,slots.2.2.1,slots.2.2.2]
    simp only [show P.kind (R.label j)=.asymptoticallyFlat from kind,
      show P.timeUnits (R.label j)=a from time,show P.gapUnits (R.label j)=g from gap,
      rr,show P.γ j (s,(L.symm y).2)=γ from gr,smul_smul,smul_zero]
    congr 1 <;> dsimp only [Hs,Qs] <;> ring
  refine ⟨pol.1,?_⟩
  rw [K,c30rTod5_flat_signed_tube_zero_shift_scales_exactly,pol.2]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Hs,Qs,E,J,f]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_installed_outer_cap_at_every_parameter_is_the_same_canonical_cartesian_model_in_its_unrounded_polar_frame

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- The actual raw and flat endpoint matrices meet in the same
genuine signed polar differential. The interpolation is nonlinear in
these matrices: transport its lapse-square, spatial Gram and shift
together, without replacing the switch by a full-tensor convex mix. -/
theorem c30rTod5_the_actual_outer_blend_at_each_parameter_keeps_its_unrotated_clock_under_the_same_true_signed_polar_change
    {K I U Lab:Type*}[TopologicalSpace K]{d:K→ℝ}{S:Set ℝ}
    {C:ActualPhysicalDoubleChartCover d I SpaceModel}
    (F:C30RTod5PhysicalRawAndModelSource C S U Lab)
    (s:ℝ)(hs:s∈S)(i:U)(l:Lab)(kind:F.kind i=.switch l)(x:ActualFillingDouble d)
    (G₀ M₀:Matrix Ix4 Ix4 ℝ)(J:Matrix Ix3 Ix3 ℝ)(gp:G₀.det<0)(gt:(G₀⁻¹) 0 0<0)
    (mp:IsUnit M₀.det)(mt:(M₀⁻¹) 0 0<0):
    let Z:=F.signedPhysicalSeed.wholeGenuineFamily
    let y:=(C.chart (F.home i)) x
    let E:=actualFillingStationaryBlock J
    x∈F.room i →
    F.G i s y=E.transpose*G₀*E →
    F.M i s y=E.transpose*M₀*E →
    actualFillingPair4 (c30rTod5GenuineNativeTemporalCutoff G₀ M₀ (F.cut i y)) (eAxis 0) (eAxis 0)<0 →
    actualFillingPair4 (Z.actualTensor s (F.home i) y) (eAxis 0) (eAxis 0)<0:=by
  intro Z y E xs raw cap ht
  have hr:(F.kind i).hasRaw:=by rw [kind];trivial
  have neg:(F.G i s y).det<0:=(F.rawFrame i hr s hs x xs).1
  have Ej:IsUnit E.det:=isUnit_iff_ne_zero.mpr (by
    intro nope
    apply ne_of_lt neg
    rw [raw,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,nope,zero_mul,mul_zero])
  have f:=EMClassification.C30RSeatEnds.the_full_nonlinear_ADM_cutoff_of_the_actual_two_physical_rim_tensors_is_exactly_the_cutoff_in_the_same_scaled_foliated_chart
    G₀ M₀ E 1 (F.cut i y) one_ne_zero (isUnit_iff_ne_zero.mpr (ne_of_lt gp)) mp Ej gt mt rfl (fun _=>rfl)
  have orig:=F.actual_physical_filling_reads_its_written_home s hs i x xs
  change Z.actualTensor s (F.home i) y=F.tensor i s y at orig
  rw [orig]
  unfold C30RTod5PhysicalRawAndModelSource.tensor
  rw [kind,raw,cap,f]
  have tang:actualFillingHeightMatrixApply E (eAxis 0)=eAxis 0:=by
    apply PiLp.ext
    intro i
    rw [show (actualFillingHeightMatrixApply E (eAxis 0)) i=(E.mulVec (fun j=>(eAxis 0) j)) i from rfl]
    rw [Matrix.mulVec, dotProduct,Fin.sum_univ_succ]
    cases i using Fin.cases <;> simp [E,actualFillingStationaryBlock,eAxis]
  rw [actualFilling_matrix_pair_same_congruence,tang]
  exact ht

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_outer_blend_at_each_parameter_keeps_its_unrotated_clock_under_the_same_true_signed_polar_change
