import integration_tod3.RestActualOriginalHarmonicTailLens
import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_STATIONARY_PULL_SMOOTH_FIELDS_R2

/-! Physical ambient germs on the actual harmonic tail, including their
orientation. The sign is proved by the three *actual* determinants, not
by uniqueness of a Hodge dual (which would fail in vacuum). -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem rest_mass_actual_harmonic_tail_has_written_window
    (H : ClassificationInput (M:=M) (S:=S)) (a : ℝ) (a0 : 0<a) (v : SpaceModel)
    {O V : Set SpaceTimeModel} {P : RestActualOriginalStationaryFields O}
    (A : RestActualSolvedHarmonicShear P V) (p : M) (x : SpaceTimeModel) (hx : x∈V)
    (far : H.R<‖(normOriginalTailFrame.symm ((normOriginalRestActualFourFrame a a0 v).symm
      (A.inverseChart x))).2‖)
    (src : restMassActualOriginalHarmonicTailPoint H a a0 v A.inverseChart x∈(extChartAt STModel p).source) :
    let f := restMassActualOriginalHarmonicTailWrittenMap H a a0 v A.inverseChart p
    ∃ W : Set SpaceTimeModel,IsOpen W ∧ x∈W ∧ W⊆V ∧ ContDiffOn ℝ ∞ f W ∧
      MapsTo f W (extChartAt STModel p).target ∧
      ∀ w∈W,(H.R<‖(normOriginalTailFrame.symm ((normOriginalRestActualFourFrame a a0 v).symm
        (A.inverseChart w))).2‖) ∧
        restMassActualOriginalHarmonicTailPoint H a a0 v A.inverseChart w∈(extChartAt STModel p).source ∧
        fderiv ℝ f w (eAxis 0)=a⁻¹ • writtenGenerator H.flow p (f w) := by
  intro f
  let l := (normOriginalTailFrame.symm : SpaceTimeModel→ℝ×SpaceModel) ∘
    (normOriginalRestActualFourFrame a a0 v).symm ∘ A.inverseChart
  have cA := ((A.inverseSmooth x hx).contDiffAt (A.isOpen.mem_nhds hx)).continuousAt
  have cl : ContinuousAt l x :=
    normOriginalTailFrame.symm.continuous.continuousAt.comp
      ((normOriginalRestActualFourFrame a a0 v).symm.continuous.continuousAt.comp cA)
  have cp : ContinuousAt (restMassActualOriginalHarmonicTailPoint H a a0 v A.inverseChart) x :=
    (H.norm_actual_original_selected_tailSweep_continuousAt (l x) far).comp cl
  have cr : ContinuousAt (fun y=>‖(l y).2‖) x :=
    continuous_norm.continuousAt.comp (continuous_snd.continuousAt.comp cl)
  have er : ∀ᶠ y in 𝓝 x,H.R<‖(l y).2‖ := cr.eventually (lt_mem_nhds far)
  have ep : ∀ᶠ y in 𝓝 x,restMassActualOriginalHarmonicTailPoint H a a0 v A.inverseChart y∈
      (extChartAt STModel p).source := cp.eventually ((isOpen_extChartAt_source p).eventually_mem src)
  have e := (A.isOpen.eventually_mem hx).and (er.and ep)
  rcases mem_nhds_iff.mp e with ⟨W,hsub,hopen,hxW⟩
  have raw (y : SpaceTimeModel) (hy : y∈W) :=
    rest_mass_actual_original_harmonic_tail_native_lens_fields H a a0 v A p y
      (hsub hy).1 (hsub hy).2.1 (hsub hy).2.2
  exact ⟨W,hopen,hxW,fun _ hy=>(hsub hy).1,
    fun y hy=>(raw y hy).1.contDiffWithinAt,
    fun y hy=>(raw y hy).2.1,
    fun y hy=>⟨(hsub hy).2.1,(hsub hy).2.2,(raw y hy).2.2.1⟩⟩

theorem rest_mass_actual_det_orientation_times_det_eq_abs (d : ℝ) (hd : d≠0) :
    restMassActualDetOrientation d*d=|d| := by
  rcases lt_or_gt_of_ne hd with h|h
  · rw [restMassActualDetOrientation,abs_of_neg h]
    field_simp
  · rw [restMassActualDetOrientation,abs_of_pos h,div_self hd,one_mul]

theorem rest_mass_actual_harmonic_tail_ambient_sign_from_original
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (a : ℝ) (a0 : 0<a) (v : SpaceModel)
    {O V : Set SpaceTimeModel} {P : RestActualOriginalStationaryFields O}
    (A : RestActualSolvedHarmonicShear P V) (p : M) (x : SpaceTimeModel) (hx : x∈V)
    (far : H.R<‖(normOriginalTailFrame.symm ((normOriginalRestActualFourFrame a a0 v).symm
      (A.inverseChart x))).2‖)
    (floor : H.TailFloor (normOriginalTailFrame.symm ((normOriginalRestActualFourFrame a a0 v).symm
      (A.inverseChart x))).2)
    (src : restMassActualOriginalHarmonicTailPoint H a a0 v A.inverseChart x∈(extChartAt STModel p).source)
    (sig : P.σ=H.normTailActualTransferSign o p ((normOriginalRestActualFourFrame a a0 v).symm
      (A.inverseChart x))*restMassActualDetOrientation
      (fluxTransferMatrix (normOriginalRestActualFourFrame a a0 v).symm.toContinuousLinearMap).det) :
    let f := restMassActualOriginalHarmonicTailWrittenMap H a a0 v A.inverseChart p
    0<o.sign p (f x)*A.toPhysicalChart.orientation*(actualChartJacobian f x).det := by
  intro f
  let k := A.inverseChart
  let J := (normOriginalRestActualFourFrame a a0 v).symm
  let y := J (k x)
  let R := H.normRealTailChart p
  let W : SpaceTimeModel→SpaceTimeModel := J ∘ k
  have fd : DifferentiableAt ℝ R y :=
    (H.norm_real_tailChart_CTop p y far src).differentiableAt (by simp)
  have kd : DifferentiableAt ℝ k x :=
    ((A.inverseSmooth x hx).contDiffAt (A.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have jd : DifferentiableAt ℝ J (k x) := J.toContinuousLinearMap.differentiableAt
  have Wd : DifferentiableAt ℝ W x := jd.comp x kd
  have Jm : actualChartJacobian J (k x)=fluxTransferMatrix J.toContinuousLinearMap := by
    ext i j
    rw [actual_axis_jacobian _ _ jd,fluxTransferMatrix_apply]
    change axisRead i (fderiv ℝ J.toContinuousLinearMap (k x) (eAxis j))=axisRead i (J.toContinuousLinearMap (eAxis j))
    rw [J.toContinuousLinearMap.fderiv]
  have Rm : (actualChartJacobian R y).det=H.normTailRealJacobianDet p y := by
    unfold ClassificationInput.normTailRealJacobianDet
    rw [actualOrientationJacobian_matrix_eq_flux]
    congr 1
    ext i j
    rw [actual_axis_jacobian _ _ fd,fluxTransferMatrix_apply]
  have detF : (actualChartJacobian f x).det=H.normTailRealJacobianDet p y*
      (fluxTransferMatrix J.toContinuousLinearMap).det*(actualChartJacobian k x).det := by
    change (actualChartJacobian (fun z=>R (W z)) x).det=_
    rw [actual_chartJacobian_comp R W x fd Wd,Matrix.det_mul]
    change (actualChartJacobian R y).det*(actualChartJacobian W x).det=_
    rw [Rm]
    change _*(actualChartJacobian (fun z=>J (k z)) x).det=_
    rw [actual_chartJacobian_comp J k x jd kd,Matrix.det_mul,Jm,mul_assoc]
  have dR : H.normTailRealJacobianDet p y≠0 := by
    unfold ClassificationInput.normTailRealJacobianDet
    rw [actualOrientationJacobian_matrix_eq_flux]
    exact H.norm_real_tailChart_matrix_nonsingular p y far floor src
  have dJ : (fluxTransferMatrix J.toContinuousLinearMap).det≠0 := by
    have L := fluxTransferMatrix_comp J.symm.toContinuousLinearMap J.toContinuousLinearMap
    have I : J.symm.toContinuousLinearMap.comp J.toContinuousLinearMap=
        ContinuousLinearMap.id ℝ SpaceTimeModel := by ext z i; exact congrArg (fun t : SpaceTimeModel=>t i) (J.symm_apply_apply z)
    have I' : fluxTransferMatrix (ContinuousLinearMap.id ℝ SpaceTimeModel)=(1 : FourMatrix) := by
      ext i j
      rw [fluxTransferMatrix_apply]
      fin_cases i <;> fin_cases j <;> simp [eAxis]
    rw [I,I'] at L
    intro Z
    have E := congrArg Matrix.det L
    rw [Matrix.det_one,Matrix.det_mul,Z,mul_zero] at E
    exact one_ne_zero E
  have dy : H.normTailPhysicalPoint y∈H.outside :=
    H.norm_actual_tail_physical_point_mem_outside y far
  have so : o.sign p (f x)=1 ∨ o.sign p (f x)= -1 := by
    have T : f x∈(extChartAt STModel p).target := (extChartAt STModel p).map_source src
    have sy : H.normTailPhysicalPoint y∈(extChartAt STModel p).source := src
    exact o.sign_unit p _ T (by
      change (extChartAt STModel p).symm ((extChartAt STModel p) (H.normTailPhysicalPoint y))∈H.outside
      rwa [(extChartAt STModel p).left_inv sy])
  have so2 : o.sign p (f x)*o.sign p (f x)=1 := by
    rcases so with s|s <;> rw [s] <;> norm_num
  change 0<o.sign p (f x)*P.σ*(actualChartJacobian f x).det
  rw [sig,detF]
  change 0<o.sign p (f x)*(o.sign p (f x)*restMassActualDetOrientation (H.normTailRealJacobianDet p y)*
    restMassActualDetOrientation (fluxTransferMatrix J.toContinuousLinearMap).det)*
    (H.normTailRealJacobianDet p y*(fluxTransferMatrix J.toContinuousLinearMap).det*
      (actualChartJacobian k x).det)
  calc
    0 < |H.normTailRealJacobianDet p y| * |(fluxTransferMatrix J.toContinuousLinearMap).det| *
        (actualChartJacobian k x).det := mul_pos (mul_pos (abs_pos.mpr dR) (abs_pos.mpr dJ)) (A.positive x hx)
    _=_ := by
      rw [←rest_mass_actual_det_orientation_times_det_eq_abs _ dR,
        ←rest_mass_actual_det_orientation_times_det_eq_abs _ dJ]
      symm
      calc
        _=(o.sign p (f x)*o.sign p (f x))*
            (restMassActualDetOrientation (H.normTailRealJacobianDet p y)*H.normTailRealJacobianDet p y)*
            (restMassActualDetOrientation (fluxTransferMatrix J.toContinuousLinearMap).det *
              (fluxTransferMatrix J.toContinuousLinearMap).det)*(actualChartJacobian k x).det := by ring
        _=_ := by rw [so2,one_mul]

#print axioms rest_mass_actual_harmonic_tail_has_written_window
#print axioms rest_mass_actual_det_orientation_times_det_eq_abs
#print axioms rest_mass_actual_harmonic_tail_ambient_sign_from_original
end
end EMClassification.Tod3.RestHarmonic
