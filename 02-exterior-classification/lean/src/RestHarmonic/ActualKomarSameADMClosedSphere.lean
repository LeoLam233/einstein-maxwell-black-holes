import integration_tod3.RestActualCorrectedKomarMassFlux

/-! The actual corrected Komar two-form is smooth in the same
normalized chart. Its exact signed surface integral needs no
additional integrability hypothesis. A vanishing flux on a
sequence of physical bounding spheres forces the same ADM mass
to be zero. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Tod4 SpinClifford ChartCovariance StationaryRicci Recovery RestNewton
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_written_Komar_smooth
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (i j : Ix4) :
    ContDiffOn ℝ ∞ (fun z=>restActualWrittenCorrectedKomarIm
      C.metric C.faraday C.electric C.magnetic C.orientation z i j) V := by
  let g := C.metric
  let B := restWrittenTimeExterior g
  have d (a b : Ix4) : ContDiffOn ℝ ∞ (fun z=>restWrittenMetricFirst g z a 0 b) V := by
    change ContDiffOn ℝ ∞ (fun z=>fderiv ℝ (fun y=>g y 0 b) z (eAxis a)) V
    exact ((C.metricSmooth 0 b).fderiv_of_isOpen C.isOpen (by simp)).clm_apply contDiffOn_const
  have bsm (a b : Ix4) : ContDiffOn ℝ ∞ (fun z=> B z a b) V := (d a b).sub (d b a)
  have vt : ContDiffOn ℝ ∞ (fun z=>Real.sqrt (-(g z).det)) V :=
    (actualMatrix_det_contDiffOn V g C.metricSmooth).neg.sqrt
      (fun z hz=>neg_ne_zero.mpr (C.negativeDet z hz).ne)
  have iv (i j : Ix4) : ContDiffOn ℝ ∞ (fun y=>(g y)⁻¹ i j) V :=
    actualMatrix_inverse_coefficient_contDiffOn V g C.metricSmooth
      (fun y hy=>(C.negativeDet y hy).ne) i j
  have rr (i j : Ix4) : ContDiffOn ℝ ∞ (fun y=>raiseTwo g B y i j) V := by
    unfold raiseTwo
    exact ContDiffOn.sum (fun a _=>ContDiffOn.sum (fun b _=>((iv i a).mul (iv j b)).mul (bsm a b)))
  have H : ContDiffOn ℝ ∞ (fun z=>C.orientation*hodgeTwo g B z i j) V := by
    apply ContDiffOn.mul contDiffOn_const
    unfold hodgeTwo
    exact (vt.div_const 2).mul (ContDiffOn.sum (fun a _=>ContDiffOn.sum
      (fun b _=>contDiffOn_const.mul (rr a b))))
  exact H.sub (contDiffOn_const.mul
    ((C.electricSmooth.mul (rest_actual_same_Hodge_twoform_smooth_on_written_chart C true i j)).sub
      (C.magneticSmooth.mul (C.fieldSmooth i j))))

theorem rest_actual_Komar_true_sphere_integrable
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (τ R : ℝ)
    (tail : ∀ x : SpaceModel,R<‖x‖→ restTimeWrittenSlice τ x∈V)
    (r : ℝ) (rR : R<r) (r0 : 0<r) :
    let H := restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation
    Integrable (restActualPhysicalOrientedFarDensity H τ C.orientation r)
      (volume : Measure SpaceModel).toSphere := by
  let _ : CompactSpace GraphUnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let H := restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation
  let J := restActualCyclicCutCurrent H τ C.orientation
  have hc (a b : Ix4) : ContinuousOn (fun x=>C.orientation*H (restTimeWrittenSlice τ x) a b)
      (restActualExteriorOpen R) :=
    continuousOn_const.mul ((rest_actual_written_Komar_smooth C a b).continuousOn.comp
      ((contDiff_const.add restSpatialToSpaceTime.contDiff : ContDiff ℝ ∞
        (restTimeWrittenSlice τ)).continuous.continuousOn) tail)
  have jc (i : Ix3) : ContinuousOn (J i) (restActualExteriorOpen R) := by
    fin_cases i
    · exact hc 2 3
    · exact hc 3 1
    · exact hc 1 2
  let h := fun n : GraphUnitSphere=>(r,n)
  have hC : Continuous h := continuous_const.prodMk continuous_id
  have hU : MapsTo h (univ : Set GraphUnitSphere) (Icc r r ×ˢ (univ : Set GraphUnitSphere)) :=
    fun _ _=>⟨⟨le_rfl,le_rfl⟩,mem_univ _⟩
  have U := (rest_actual_exterior_angular_density_continuous_annulus R r r rR r0 J jc).comp hC.continuousOn hU
  have W : Continuous (fun n=>actualMPNormalSphereRead J 0 r n) := continuousOn_univ.mp U
  change Integrable (restActualPhysicalOrientedFarDensity H τ C.orientation r) _
  rw [show restActualPhysicalOrientedFarDensity H τ C.orientation r=
    (fun n=>actualMPNormalSphereRead J 0 r n) from
    funext (rest_actual_paired_spherical_density_is_normal_flux H τ C.orientation r)]
  exact W.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))

theorem rest_actual_corrected_Komar_same_ADM_exact_flux_at_infinity
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (M : ℝ)
    (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 M)) :
    let H := restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation
    Tendsto (fun r=>∫ n : GraphUnitSphere,restActualPhysicalOrientedFarDensity H τ C.orientation r n
      ∂(volume : Measure SpaceModel).toSphere) atTop (𝓝 (-(8*Real.pi*M))) := by
  let H := restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation
  have I : ∀ᶠ r : ℝ in atTop,Integrable (restActualPhysicalOrientedFarDensity H τ C.orientation r)
      (volume : Measure SpaceModel).toSphere := by
    filter_upwards [eventually_gt_atTop S,eventually_gt_atTop (0:ℝ)] with r hR h0
    exact rest_actual_Komar_true_sphere_integrable C τ S tail r hR h0
  have B := rest_actual_corrected_Komar_mass_angular_flux_limit L tail I
  have Z := tendsto_nhds_unique (norm_actual_ADM_same_physical_sphere_mass_limit L tail) adm
  have g : L.coefficient (.inl (0,0))=2*M := by linarith only [Z]
  rw [g] at B
  have T := B.const_mul (4*Real.pi)
  rw [show (4*Real.pi)*(-(2*M))=-(8*Real.pi*M) by ring] at T
  apply T.congr
  intro r
  unfold restActualPhysicalOrientedFarSphericalAverage restActualSphereNormalizedAverage
  field_simp [ne_of_gt Real.pi_pos]

theorem rest_actual_original_empty_end_Komar_forces_same_ADM_zero
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (M : ℝ)
    (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 M))
    (spheres : ℕ→ℝ) (infty : Tendsto spheres atTop atTop)
    (bound : let H := restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation
      ∀ n : ℕ, (∫ y : GraphUnitSphere,restActualPhysicalOrientedFarDensity H τ C.orientation (spheres n) y
        ∂(volume : Measure SpaceModel).toSphere)=0) : M=0 := by
  have T := (rest_actual_corrected_Komar_same_ADM_exact_flux_at_infinity L tail M adm).comp infty
  have U : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 (-(8*Real.pi*M))) :=
    T.congr bound
  have q := tendsto_nhds_unique U tendsto_const_nhds
  rcases mul_eq_zero.mp (neg_eq_zero.mp q) with K | Z
  · exact ((mul_ne_zero (by norm_num) Real.pi_pos.ne') K).elim
  · exact Z

#print axioms rest_actual_written_Komar_smooth
#print axioms rest_actual_Komar_true_sphere_integrable
#print axioms rest_actual_corrected_Komar_same_ADM_exact_flux_at_infinity
#print axioms rest_actual_original_empty_end_Komar_forces_same_ADM_zero
end
end EMClassification.Tod3.RestHarmonic
