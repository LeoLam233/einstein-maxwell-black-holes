import integration_tod3.RestActualNativeKomarWholeTail
import integration_tod3.StationaryActualSpatialReflection
import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_INPUT_PHYSICAL_REST_CHART_R9
import TOD2_NORM_ACTUAL_FLOWBOX_CONTRACTION_TRANSPORT_R7
import TOD2_NORM_ACTUAL_ORIGINAL_TAIL_ORIENTATION_COCYCLE

/-! The actual original-H harmonic injection. Compose the solved whole
shear with the true constant rest frame and the real stationary tail
map. Its time-column, tensors and real potentials are the same original
physical fields, including in a varying ambient chart. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem rest_mass_actual_coord_two_pull_comp
    (f k : SpaceTimeModel→SpaceTimeModel) (B : Cov2) (x : SpaceTimeModel)
    (hf : DifferentiableAt ℝ f (k x)) (hk : DifferentiableAt ℝ k x) :
    actualCoordinatePull (f ∘ k) B x=actualCoordinatePull k (actualCoordinatePull f B) x := by
  unfold actualCoordinatePull
  rw [show actualChartJacobian (f ∘ k) x=actualChartJacobian f (k x)*actualChartJacobian k x
    from actual_chartJacobian_comp f k x hf hk,Matrix.transpose_mul]
  noncomm_ring

theorem rest_mass_actual_true_harmonic_shear_preserves_axis_vector
    {O V : Set SpaceTimeModel} {P : RestActualOriginalStationaryFields O}
    (A : RestActualSolvedHarmonicShear P V) (x : SpaceTimeModel) (hx : x∈V) :
    fderiv ℝ A.inverseChart x (eAxis 0)=eAxis 0 := by
  have d := ((A.inverseSmooth x hx).contDiffAt (A.isOpen.mem_nhds hx)).differentiableAt (by simp)
  apply PiLp.ext
  intro i
  change (fderiv ℝ A.inverseChart x (eAxis 0)) i=eAxis 0 i
  rw [←actual_axis_jacobian _ _ d,A.time x hx]
  rfl

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def restMassActualOriginalHarmonicTailPoint
    (H : ClassificationInput (M:=M) (S:=S)) (a : ℝ) (a0 : 0<a) (v : SpaceModel)
    (k : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel) : M :=
  H.tailSweep (normOriginalTailFrame.symm ((normOriginalRestActualFourFrame a a0 v).symm (k x)))

def restMassActualOriginalHarmonicTailWrittenMap
    (H : ClassificationInput (M:=M) (S:=S)) (a : ℝ) (a0 : 0<a) (v : SpaceModel)
    (k : SpaceTimeModel→SpaceTimeModel) (p : M) : SpaceTimeModel→SpaceTimeModel :=
  extChartAt STModel p ∘ restMassActualOriginalHarmonicTailPoint H a a0 v k

theorem rest_mass_actual_original_harmonic_tail_native_lens_fields
    (H : ClassificationInput (M:=M) (S:=S)) (a : ℝ) (a0 : 0<a) (v : SpaceModel)
    {O V : Set SpaceTimeModel} {P : RestActualOriginalStationaryFields O}
    (A : RestActualSolvedHarmonicShear P V) (p : M) (x : SpaceTimeModel) (hx : x∈V)
    (far : H.R<‖(normOriginalTailFrame.symm ((normOriginalRestActualFourFrame a a0 v).symm
      (A.inverseChart x))).2‖)
    (src : restMassActualOriginalHarmonicTailPoint H a a0 v A.inverseChart x∈(extChartAt STModel p).source) :
    let f := restMassActualOriginalHarmonicTailWrittenMap H a a0 v A.inverseChart p
    ContDiffAt ℝ ∞ f x ∧ f x∈(extChartAt STModel p).target ∧
      fderiv ℝ f x (eAxis 0)=a⁻¹ • writtenGenerator H.flow p (f x) ∧
      ∀ (Q : MetricField M),StationaryTensor H.flow Q →
        actualCoordinatePull A.inverseChart
          (actualCoordinatePull (normOriginalRestActualFourFrame a a0 v).symm (fun z=>Matrix.of (H.normRealTailWrittenTensor Q z))) x=
        actualCoordinatePull f (coordTensor Q p) x := by
  intro f
  let J := (normOriginalRestActualFourFrame a a0 v).symm
  let k := A.inverseChart
  let y := J (k x)
  let f₀ := H.normRealTailChart p
  let W := J ∘ k
  have kS : ContDiffAt ℝ ∞ k x := (A.inverseSmooth x hx).contDiffAt (A.isOpen.mem_nhds hx)
  have jS : ContDiffAt ℝ ∞ J (k x) := J.toContinuousLinearMap.contDiff.contDiffAt
  have wS : ContDiffAt ℝ ∞ W x := jS.comp x kS
  have fS : ContDiffAt ℝ ∞ f₀ y := H.norm_real_tailChart_CTop p y far src
  have fd : DifferentiableAt ℝ f₀ y := fS.differentiableAt (by simp)
  have kd : DifferentiableAt ℝ k x := kS.differentiableAt (by simp)
  have jd : DifferentiableAt ℝ J (k x) := jS.differentiableAt (by simp)
  have Wd : DifferentiableAt ℝ W x := wS.differentiableAt (by simp)
  have hW : fderiv ℝ W x (eAxis 0)=a⁻¹ • eAxis 0 := by
    change fderiv ℝ (J.toContinuousLinearMap ∘ k) x (eAxis 0)=a⁻¹ • eAxis 0
    rw [(J.toContinuousLinearMap.hasFDerivAt.comp x kd.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply,rest_mass_actual_true_harmonic_shear_preserves_axis_vector A x hx]
    exact norm_original_rest_four_coefficients_are_true_time_scale a a0 v
  have tf : f=f₀ ∘ W := rfl
  have ftop : ContDiffAt ℝ ∞ f x := by
    rw [tf]
    exact fS.comp x wS
  refine ⟨ftop,(extChartAt STModel p).map_source src,?_,?_⟩
  · rw [tf,(fd.hasFDerivAt.comp x Wd.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,
      hW,map_smul,H.norm_real_tailChart_generator_exact p y far src]
    rfl
  · intro Q hQ
    let T : Cov2 := fun z=>Matrix.of (H.normRealTailWrittenTensor Q z)
    have raw : T y=actualCoordinatePull f₀ (coordTensor Q p) y := by
      have E := H.norm_real_tailChart_matrix_pull Q hQ p y far src
      have Jd : fluxTransferMatrix (fderiv ℝ f₀ y)=actualChartJacobian f₀ y := by
        ext i j
        rw [fluxTransferMatrix_apply,actual_axis_jacobian f₀ y fd]
      rw [Jd] at E
      exact E
    change actualCoordinatePull k (actualCoordinatePull J T) x=actualCoordinatePull f (coordTensor Q p) x
    rw [←rest_mass_actual_coord_two_pull_comp (J : SpaceTimeModel→SpaceTimeModel) k T x jd kd,tf,
      rest_mass_actual_coord_two_pull_comp f₀ W _ x fd Wd]
    change (actualChartJacobian W x).transpose*T y*actualChartJacobian W x=
      (actualChartJacobian W x).transpose*actualCoordinatePull f₀ (coordTensor Q p) y*actualChartJacobian W x
    rw [raw]

theorem rest_mass_actual_original_harmonic_tail_reads_same_shifted_germ_scalars
    (H : ClassificationInput (M:=M) (S:=S)) (u : M→ℝ)
    (stationary : ∀ y∈H.outside,∀ t : ℝ,u (H.flow.eval t y)=u y)
    (a : ℝ) (a0 : 0<a) (v : SpaceModel) (k : SpaceTimeModel→SpaceTimeModel)
    (x : SpaceTimeModel)
    (far : H.R<‖(normOriginalTailFrame.symm ((normOriginalRestActualFourFrame a a0 v).symm (k x))).2‖) :
    (H.normOriginalSameRestPotential u a a0 v ∘ k) x=
      a⁻¹*u (restMassActualOriginalHarmonicTailPoint H a a0 v k x) := by
  let z := (normOriginalRestActualFourFrame a a0 v).symm (k x)
  let ξ := normOriginalTailFrame.symm z
  have inD : H.selectedEnd.ι ξ.2∈H.outside := by
    have t0 := H.norm_actual_tail_physical_point_mem_outside (normOriginalTailFrame (0,ξ.2)) (by
      simpa only [normOriginalTailFrame.symm_apply_apply] using far)
    change H.flow.eval (normOriginalTailFrame.symm (normOriginalTailFrame (0,ξ.2))).1
      (H.selectedEnd.ι (normOriginalTailFrame.symm (normOriginalTailFrame (0,ξ.2))).2)∈H.outside at t0
    simpa only [normOriginalTailFrame.symm_apply_apply,H.flow.zero] using t0
  change a⁻¹*u (H.selectedEnd.ι (normOriginalRestDensitySpatialCL z))=a⁻¹*u (H.flow.eval ξ.1 (H.selectedEnd.ι ξ.2))
  rw [←norm_original_tail_frame_symm_space_reads_native_projection,stationary _ inD ξ.1]

#print axioms rest_mass_actual_coord_two_pull_comp
#print axioms rest_mass_actual_true_harmonic_shear_preserves_axis_vector
#print axioms rest_mass_actual_original_harmonic_tail_native_lens_fields
#print axioms rest_mass_actual_original_harmonic_tail_reads_same_shifted_germ_scalars
end
end EMClassification.Tod3.RestHarmonic
