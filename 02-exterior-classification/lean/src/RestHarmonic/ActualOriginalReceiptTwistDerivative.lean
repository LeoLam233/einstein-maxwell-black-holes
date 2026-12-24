import integration_tod3.RestActualOriginalPhysicalEndReceipt
import integration_tod3.RestActualOriginalNativeTwistRead

/-! Actual corrected twist derivative of the same solved harmonic
fields, without requiring a globally chosen spacelike graph. All
local representatives come from the original physical field and
actual chart composite at the current point. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem rest_mass_actual_primitive_along_scaled_physical_time_has_Komar_row
    (H : ClassificationInput (M:=M) (S:=S)) (K : MetricField M) (ψ : M→ℝ)
    (p : M) (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel) (c : ℝ)
    (d : DifferentiableAt ℝ f x) (fr : f x∈(extChartAt STModel p).target)
    (Dψ : HasMFDerivAt STModel RModel ψ ((extChartAt STModel p).symm (f x))
      (K ((extChartAt STModel p).symm (f x)) (H.T ((extChartAt STModel p).symm (f x)))))
    (time : fderiv ℝ f x (eAxis 0)=c • writtenGenerator H.flow p (f x)) :
    HasFDerivAt (fun z=>c^2*ψ ((extChartAt STModel p).symm (f z)))
      (chartB (fun z=>c • actualCoordinatePull f (coordTensor K p) z) x (eAxis 0)) x := by
  let K₀ := coordTensor K p
  let T := writtenGenerator H.flow p
  have D := actualOriginalPrimitive_chartDerivative H K ψ p (f x) fr Dψ
  have C₀ : physicalOneCoord K H.T p (f x)=chartB K₀ (f x) (T (f x)) := by
    apply ContinuousLinearMap.ext
    intro w
    rw [←sum_smul_eAxis w,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,map_smul]
    apply congrArg (fun r : ℝ=>w j • r)
    have E := actualOriginalPrimitive_chart_contraction H K ψ p (f x) fr Dψ j
    rw [chartPartial,D.fderiv] at E
    exact E.trans ((chartB_argRightAxis K₀ (f x) (T (f x)) j).symm)
  have gD := (D.comp x d.hasFDerivAt).const_mul (c^2)
  rw [C₀] at gD
  have E : chartB (fun z=>c • actualCoordinatePull f K₀ z) x (eAxis 0)=
      c^2 • ((chartB K₀ (f x) (T (f x))).comp (fderiv ℝ f x)) := by
    apply ContinuousLinearMap.ext
    intro w
    rw [←sum_smul_eAxis w,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul]
    apply congrArg (fun r : ℝ=>w i • r)
    rw [chartB_axes,Matrix.smul_apply,smul_eq_mul,actual_coordinatePull_chartB f K₀ x d 0 i,
      time,map_smul,_root_.smul_apply,smul_eq_mul,_root_.smul_apply,
      ContinuousLinearMap.comp_apply,smul_eq_mul]
    change c*(c*(chartB K₀ (f x) (T (f x)) (fderiv ℝ f x (eAxis i))))=
      c^2*(chartB K₀ (f x) (T (f x)) (fderiv ℝ f x (eAxis i)))
    ring
  change HasFDerivAt _ (chartB (fun z=>c • actualCoordinatePull f K₀ z) x (eAxis 0)) x
  rw [E]
  exact gD

theorem rest_mass_actual_original_receipt_twist_derivative_same_harmonic_field
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (x : SpaceTimeModel) (hx : x∈D.V)
    (far : H.R<‖(normOriginalTailFrame.symm ((normOriginalRestActualFourFrame D.a D.a0 D.m).symm
      (D.A.inverseChart x))).2‖)
    (floor : H.TailFloor (normOriginalTailFrame.symm ((normOriginalRestActualFourFrame D.a D.a0 D.m).symm
      (D.A.inverseChart x))).2) :
    let C := D.A.toPhysicalChart
    let K := restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation
    HasFDerivAt (restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart)
      (chartB K x (eAxis 0)) x := by
  intro C K
  let Ξ := restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart
  let p := Ξ x
  let e := extChartAt STModel p
  let f := restMassActualOriginalHarmonicTailWrittenMap H D.a D.a0 D.m D.A.inverseChart p
  let c := D.a⁻¹
  have src : Ξ x∈e.source := mem_extChartAt_source p
  obtain ⟨U,op,hU,hUV,fs,ft,uD⟩ :=
    rest_mass_actual_harmonic_tail_has_written_window H D.a D.a0 D.m D.A p x hx far src
  let B := actualCorrectedTwistTwo H D.orientation D.electric D.magnetic
  have n : ∀ᶠ y in 𝓝 x,y∈U := op.eventually_mem hU
  have read (y : SpaceTimeModel) (hy : y∈U) : e.symm (f y)=Ξ y := e.left_inv (uD y hy).2.1
  have out0 : Ξ x∈H.outside := H.norm_actual_tail_physical_point_mem_outside _ far
  have out : e.symm (f x)∈H.outside := (read x hU).symm ▸ out0
  have dd (z : SpaceTimeModel) (hz : z∈U) :=
    (rest_mass_actual_original_harmonic_tail_native_lens_fields H D.a D.a0 D.m D.A p z
        (hUV hz) (uD z hz).1 (uD z hz).2.1).2.2.2
  have Gm : C.metric=ᶠ[𝓝 x]actualCoordinatePull f (coordTensor H.g p) := by
    filter_upwards [n] with y hy
    change D.A.toPhysicalChart.metric y=_
    rw [D.A.physical_chart_is_literal.1,D.preMetric]
    exact dd y hy H.g H.metric_stationary
  have Fm : C.faraday x=actualCoordinatePull f (coordTensor H.F p) x := by
    change D.A.toPhysicalChart.faraday x=_
    rw [D.A.physical_chart_is_literal.2.1,D.preFaraday]
    exact dd x hU H.F H.field_stationary
  have EM : C.electric x=c*D.electric (e.symm (f x)) := by
    change D.A.toPhysicalChart.electric x=_
    rw [D.A.physical_chart_is_literal.2.2.1,D.preElectric,read x hU]
    exact rest_mass_actual_original_harmonic_tail_reads_same_shifted_germ_scalars H D.electric
      (fun z hz t=>(D.potentialsStationary z hz t).1) D.a D.a0 D.m D.A.inverseChart x far
  have BM : C.magnetic x=c*D.magnetic (e.symm (f x)) := by
    change D.A.toPhysicalChart.magnetic x=_
    rw [D.A.physical_chart_is_literal.2.2.2.1,D.preMagnetic,read x hU]
    exact rest_mass_actual_original_harmonic_tail_reads_same_shifted_germ_scalars H D.magnetic
      (fun z hz t=>(D.potentialsStationary z hz t).2) D.a D.a0 D.m D.A.inverseChart x far
  have sig : D.P.σ=H.normTailActualTransferSign D.orientation p
      ((normOriginalRestActualFourFrame D.a D.a0 D.m).symm (D.A.inverseChart x))*
      restMassActualDetOrientation (fluxTransferMatrix
        (normOriginalRestActualFourFrame D.a D.a0 D.m).symm.toContinuousLinearMap).det :=
    D.ambientOrientation x hx p src
  have ori := rest_mass_actual_harmonic_tail_ambient_sign_from_original H D.orientation D.a D.a0 D.m
      D.A p x hx far floor src sig
  have eq := rest_mass_actual_written_corrected_Komar_local
    (g:=C.metric) (g':=actualCoordinatePull f (coordTensor H.g p))
    (F:=C.faraday) (F':=actualCoordinatePull f (coordTensor H.F p))
    (a:=C.electric) (a':=fun y=>c*D.electric (e.symm (f y)))
    (b:=C.magnetic) (b':=fun y=>c*D.magnetic (e.symm (f y))) x C.orientation Gm Fm EM BM
  have W : K x=c • actualCoordinatePull f (coordTensor B p) x :=
    eq.trans (rest_mass_actual_normalized_written_Komar_reads_one_ambient_form H D.orientation D.electric
      D.magnetic p f U op fs ft c (fun y hy=>(uD y hy).2.2) x hU out C.orientation C.sign ori)
  have h := rest_mass_actual_primitive_along_scaled_physical_time_has_Komar_row H B D.twist p f x c
    (((fs x hU).contDiffAt (op.mem_nhds hU)).differentiableAt (by simp))
    (ft hU) (D.dTwist _ out) (uD x hU).2.2
  have E : restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
      =ᶠ[𝓝 x](fun y=>c^2*D.twist (e.symm (f y))) := by
    filter_upwards [n] with y hy
    change c^2*D.twist (Ξ y)=c^2*D.twist (e.symm (f y))
    rw [read y hy]
  have same : chartB K x (eAxis 0)=
      chartB (fun y=>c • actualCoordinatePull f (coordTensor B p) y) x (eAxis 0) := by
    exact norm_chart_covector_eq_from_axes
      (fun y=>chartB K y (eAxis 0))
      (fun y=>chartB (fun w=>c • actualCoordinatePull f (coordTensor B p) w) y (eAxis 0)) x
      (fun j=>by rw [chartB_axes,chartB_axes]; exact congrArg (fun X : FourMatrix=>X 0 j) W)
  rw [same]
  exact h.congr_of_eventuallyEq E

#print axioms rest_mass_actual_primitive_along_scaled_physical_time_has_Komar_row
#print axioms rest_mass_actual_original_receipt_twist_derivative_same_harmonic_field
end
end EMClassification.Tod3.RestHarmonic
