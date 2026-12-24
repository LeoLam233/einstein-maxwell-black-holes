import integration_tod3.RestActualOriginalReceiptTwistDerivative
import integration_tod3.RestActualKomarSameADMClosedSphere
import integration_tod3.RestActualPhysicalErnstEndRead
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Smoothness on the real harmonic end of the *original* C30R spacetime.
The twist's smoothness on the actual spatial slice is proved, not assumed:
its derivative there is the same corrected Komar row built from the measured
metric and both measured Maxwell fields. The lapse is asserted smooth only
where its radicand is positive. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Tod4 RestHarmonic StationaryRicci
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
variable {P S:Type*} [TopologicalSpace P] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel P] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ P] [IsManifold CutModel ∞ S]

def trueOuterErnstLapse (H:ClassificationInput (M:=P) (S:=S)) (τ:ℝ)
    (O:RestActualOriginalPhysicalEndReceipt H τ) (y:SpaceModel) : ℝ :=
  let C:=O.A.toPhysicalChart
  let ψ:=restMassActualOriginalHarmonicTwist H O.twist O.a O.a0 O.m O.A.inverseChart
  let w:=restTimeWrittenSlice τ y
  Real.sqrt (-C.metric w 0 0 / Complex.normSq ((1-C.ernst ψ w)/2))

theorem original_spatial_twist_smooth (H:ClassificationInput (M:=P) (S:=S)) (τ:ℝ)
    (O:RestActualOriginalPhysicalEndReceipt H τ) :
    let ψ:=restMassActualOriginalHarmonicTwist H O.twist O.a O.a0 O.m O.A.inverseChart
    ContDiffOn ℝ ∞ (ψ ∘ restTimeWrittenSlice τ) {y:SpaceModel | O.productRadius<‖y‖} := by
  intro ψ
  let w:=restTimeWrittenSlice τ
  let C:=O.A.toPhysicalChart
  let K:=restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation
  let U:Set SpaceModel:={y|O.productRadius<‖y‖}
  have uop:IsOpen U:=isOpen_lt continuous_const continuous_norm
  have ws:ContDiff ℝ ∞ w:=contDiff_const.add restSpatialToSpaceTime.contDiff
  have wV:MapsTo w U O.V:=fun y hy=>(O.simultaneousCut y hy).1
  have df (y:SpaceModel) (hy:y∈U) :
      HasFDerivAt (ψ ∘ w) ((chartB K (w y) (eAxis 0)).comp restSpatialToSpaceTime) y := by
    obtain ⟨v,r,floor,_⟩:=O.simultaneousCut y hy
    exact (rest_mass_actual_original_receipt_twist_derivative_same_harmonic_field H τ O _ v r floor).comp y
      (rest_time_written_slice_hasFDerivAt τ y)
  have ds : ContDiffOn ℝ ∞ (fun y=>(chartB K (w y) (eAxis 0)).comp restSpatialToSpaceTime) U := by
    apply contDiffOn_clm_apply.mpr
    intro v
    change ContDiffOn ℝ ∞ (fun y=>chartB K (w y) (eAxis 0) (restSpatialToSpaceTime v)) U
    simp_rw [chartB_eval]
    exact ContDiffOn.sum (fun i _=>ContDiffOn.sum (fun j _=>
      ((rest_actual_written_Komar_smooth C i j).comp ws.contDiffOn wV).mul contDiffOn_const))
  apply (contDiffOn_infty_iff_fderiv_of_isOpen uop).2
  exact ⟨fun y hy=>(df y hy).differentiableAt.differentiableWithinAt,
    ds.congr (fun y hy=>(df y hy).fderiv)⟩

theorem original_positive_lapse_smooth (H:ClassificationInput (M:=P) (S:=S)) (τ:ℝ)
    (O:RestActualOriginalPhysicalEndReceipt H τ) (y:SpaceModel)
    (far:O.productRadius<‖y‖) (positive:0<trueOuterErnstLapse H τ O y) :
    ContDiffAt ℝ ∞ (trueOuterErnstLapse H τ O) y := by
  let w:=restTimeWrittenSlice τ
  let C:=O.A.toPhysicalChart
  let ψ:=restMassActualOriginalHarmonicTwist H O.twist O.a O.a0 O.m O.A.inverseChart
  let U:Set SpaceModel:={q|O.productRadius<‖q‖}
  have uop:IsOpen U:=isOpen_lt continuous_const continuous_norm
  have ws:ContDiff ℝ ∞ w:=contDiff_const.add restSpatialToSpaceTime.contDiff
  have wV:MapsTo w U O.V:=fun z hz=>(O.simultaneousCut z hz).1
  have gm:ContDiffOn ℝ ∞ (fun z=>C.metric (w z) 0 0) U:=(C.metricSmooth 0 0).comp ws.contDiffOn wV
  have ee:ContDiffOn ℝ ∞ (fun z=>C.electric (w z)) U:=C.electricSmooth.comp ws.contDiffOn wV
  have bb:ContDiffOn ℝ ∞ (fun z=>C.magnetic (w z)) U:=C.magneticSmooth.comp ws.contDiffOn wV
  have tw:ContDiffOn ℝ ∞ (ψ ∘ w) U:=original_spatial_twist_smooth H τ O
  have er:ContDiffOn ℝ ∞ (fun z=>C.ernst ψ (w z)) U :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn ((gm.neg.sub (ee.pow 2)).sub (bb.pow 2))).add
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn tw))
  let u:=fun z=>(1-C.ernst ψ (w z))/2
  have us:ContDiffOn ℝ ∞ u U:=(contDiffOn_const.sub er).div_const _
  have norm:ContDiffOn ℝ ∞ (fun z=>Complex.normSq (u z)) U := by
    simpa only [Complex.normSq_eq_norm_sq,Function.comp_def] using (contDiff_norm_sq ℝ).comp_contDiffOn us
  have rpos : 0< -C.metric (w y) 0 0/Complex.normSq (u y) := Real.sqrt_pos.mp positive
  have nz:Complex.normSq (u y)≠0:=by
    intro zero
    rw [zero,div_zero] at rpos
    exact lt_irrefl _ rpos
  have numerator:=gm.neg.contDiffAt (uop.mem_nhds far)
  have denominator:=norm.contDiffAt (uop.mem_nhds far)
  exact (numerator.div denominator nz).sqrt rpos.ne'

#print axioms original_spatial_twist_smooth
#print axioms original_positive_lapse_smooth
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin