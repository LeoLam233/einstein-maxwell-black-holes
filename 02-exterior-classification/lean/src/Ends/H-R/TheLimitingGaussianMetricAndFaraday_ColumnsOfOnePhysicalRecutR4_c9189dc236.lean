import C30RSeatEndsTheWholePhysicalFourDimensionalGaussianFaradayLimitRetainsBothElectricLegsAndItsMagneticScreenUnderEveryTrueConstantCorotatingPhaseOnTheSameChargedLabelR2
import C30RSeatEndsTheActualNormalizedAnnularMaterialWriterOfTheChargedEndIsExactlyItsOriginalScaledGaussianWriterInEveryGenuineReceivingChartAfterOneBoundedCorotatingPhaseR2
open Set Filter Function Matrix MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "D" => originalNHNativeAngularDerivative
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C]

local notation "Z" => actualNHSpacetimePhase Y

def genuineCorotatingCoordinateEncoder:Z→L[ℝ]E:=
 (ContinuousLinearMap.fst ℝ ℝ (ℝ×Y)).smulRight (eAxis 0)+
 ((ContinuousLinearMap.fst ℝ ℝ Y).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Y))).smulRight (eAxis 1)+
 chargedGaussianAngleInjection.comp ((ContinuousLinearMap.snd ℝ ℝ Y).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Y)))

def nativeAngularFlightCoordinates(k:C)(t r:E→ℝ)(X:E→C)(z:E):Z:=(t z,r z,chartAt Y k (X z))

theorem the_true_gaussian_receiving_coordinates_of_a_moving_spacetime_mark_read_its_time_radius_and_actual_intrinsic_angular_columns
 (k:C)(t r:E→ℝ)(X:E→C)(z:E)(ht:DifferentiableAt ℝ t z)(hr:DifferentiableAt ℝ r z)
 (hx:MDifferentiableAt NativeSpaceTimeModel PC X z)(rec:X z∈(chartAt Y k).source):
 DifferentiableAt ℝ (nativeAngularFlightCoordinates k t r X) z ∧
 ∀w:E,fderiv ℝ (nativeAngularFlightCoordinates k t r X) z w=
   (fderiv ℝ t z w,fderiv ℝ r z w,mfderiv PC PC (chartAt Y k) (X z) (mfderiv NativeSpaceTimeModel PC X z w)):=by
 let e:=chartAt Y k
 have es:ContMDiffAt PC PC ∞ e (X z):=(contMDiffOn_chart (I:=PC) (x:=k)).contMDiffAt (e.open_source.mem_nhds rec)
 have de:=es.mdifferentiableAt (by simp)
 have eX:HasFDerivAt (e ∘ X) ((mfderiv PC PC e (X z)).comp (mfderiv NativeSpaceTimeModel PC X z)) z:=
   (de.hasMFDerivAt.comp z hx.hasMFDerivAt).hasFDerivAt
 have h:=ht.hasFDerivAt.prodMk (hr.hasFDerivAt.prodMk eX)
 refine ⟨h.differentiableAt,?_⟩
 intro w
 exact DFunLike.congr_fun h.fderiv w

/-- This is the actual pull of the metric on the material density-radius
chart. The angular arguments remain vectors of its physical tangent space. -/
theorem the_same_limiting_material_metric_of_any_real_angular_flight_is_the_radial_model_on_its_actual_intrinsic_spacetime_columns
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)(Γ:C→ℝ)
 (gs:ContMDiff PC RModel ∞ Γ)(W:(x:C)→TangentSpace PC x)
 (read:∀i y:C,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y))
 (radial:OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ)
 (k:C)(t r:E→ℝ)(X:E→C)(z:E)(ht:DifferentiableAt ℝ t z)(hr:DifferentiableAt ℝ r z)
 (hx:MDifferentiableAt NativeSpaceTimeModel PC X z)(rec:X z∈(chartAt Y k).source)
 (ball:chartAt Y k (X z)∈Metric.ball (chartAt Y k k) (A k).d):
 let F:=fun p:E=>originalChargedNativePhaseVector (nativeAngularFlightCoordinates k t (fun w=>Γ (X w)*r w) X p)
 ∀u v:E,
 chartB (A k).A.metric (F z) (fderiv ℝ F z u) (fderiv ℝ F z v)=
 Γ (X z)*(fderiv ℝ t z u*fderiv ℝ r z v+fderiv ℝ t z v*fderiv ℝ r z u-(r z)^2*fderiv ℝ t z u*fderiv ℝ t z v)+
 actualOriginalChargedTangentGram A (X z)
  (mfderiv NativeSpaceTimeModel PC X z u+(r z*fderiv ℝ t z u) • W (X z))
  (mfderiv NativeSpaceTimeModel PC X z v+(r z*fderiv ℝ t z v) • W (X z)):=by
 intro F u v
 let e:=chartAt Y k
 let F₀:=nativeAngularFlightCoordinates k t r X
 let G:=originalChargedNativeGammaRadius (Γ ∘ e.symm)
 let φ:=genuineCorotatingCoordinateEncoder
 have pp:=the_true_gaussian_receiving_coordinates_of_a_moving_spacetime_mark_read_its_time_radius_and_actual_intrinsic_angular_columns k t r X z ht hr hx rec
 have gS:DifferentiableAt ℝ (Γ ∘ e.symm) (F₀ z).2.2:=(contMDiffAt_iff_contDiffAt.mp ((gs _).comp _ ((contMDiffOn_chart_symm (I:=PC) (x:=k)).contMDiffAt (e.open_target.mem_nhds (e.map_source rec))))).differentiableAt (by simp)
 have angle(q:Z):DifferentiableAt ℝ (fun z:Z=>z.2.2) q:=differentiableAt_snd.comp q differentiableAt_snd
 have radius(q:Z):DifferentiableAt ℝ (fun z:Z=>z.2.1) q:=differentiableAt_fst.comp q differentiableAt_snd
 have gt₀:DifferentiableAt ℝ ((Γ ∘ e.symm) ∘ (fun q:Z=>q.2.2)) (F₀ z):=DifferentiableAt.comp (g:=Γ ∘ e.symm) (f:=fun q:Z=>q.2.2) (F₀ z) gS (angle _)
 have dg:DifferentiableAt ℝ G (F₀ z):=(show DifferentiableAt ℝ (fun q:Z=>q.1) (F₀ z) from differentiableAt_fst).prodMk ((gt₀.mul (radius _)).prodMk (angle _))
 have same:F=ᶠ[𝓝 z](φ ∘ (G ∘ F₀)):=by
   filter_upwards [hx.continuousAt.eventually (e.open_source.mem_nhds rec)] with w hw
   change originalChargedNativePhaseVector (t w,Γ (X w)*r w,e (X w))=originalChargedNativePhaseVector (t w,Γ (e.symm (e (X w)))*r w,e (X w))
   rw [e.left_inv hw]
 have dF:fderiv ℝ F z=φ.comp ((fderiv ℝ G (F₀ z)).comp (fderiv ℝ F₀ z)):=
   ((φ.hasFDerivAt.comp z (dg.hasFDerivAt.comp z pp.1.hasFDerivAt)).congr_of_eventuallyEq same).fderiv
 have rb:=radial k (F₀ z) ball (fderiv ℝ F₀ z u) (fderiv ℝ F₀ z v)
 have gg:=every_genuine_Gaussian_horizon_angle_chart_reads_the_same_physical_tangent_Gram_with_its_own_actual_manifold_derivative A k (X z) rec ball
 let du:=mfderiv NativeSpaceTimeModel PC X z
 let eu:=mfderiv PC PC e (X z)
 have wrow:=read k (X z) rec ball
 have gt:=gg (du u+(r z*fderiv ℝ t z u) • W (X z)) (du v+(r z*fderiv ℝ t z v) • W (X z))
 rw [same.self_of_nhds,dF]
 change chartB (A k).A.metric (originalChargedNativePhaseVector (G (F₀ z))) (originalChargedNativePhaseVector (fderiv ℝ G (F₀ z) (fderiv ℝ F₀ z u))) (originalChargedNativePhaseVector (fderiv ℝ G (F₀ z) (fderiv ℝ F₀ z v)))=_
 rw [rb]
 change actualNHSameOneNormalizedModel _ (Γ (e.symm (e (X z)))) (r z) _ (fderiv ℝ F₀ z u) (fderiv ℝ F₀ z v)=_
 rw [e.left_inv rec,pp.2 u,pp.2 v]
 simp only [actualNHSameOneNormalizedModel]
 simp only [map_add,map_smul,wrow] at gt
 rw [gt]
 simp only [map_add,map_smul] <;> rfl

/-- The magnetic and electric terms use the very same intrinsic angular
differential as the metric, including when time and radius both vary. -/
theorem the_same_limiting_material_Faraday_form_of_a_true_angular_flight_is_its_intrinsic_radial_electric_wedge_and_magnetic_form_on_all_four_columns
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (angular:∀k,originalHorizonDataDependOnTheSameActualAngularPlane (A k).A)
 (k:C)(t r:E→ℝ)(X:E→C)(z:E)(ht:DifferentiableAt ℝ t z)(hr:DifferentiableAt ℝ r z)
 (hx:MDifferentiableAt NativeSpaceTimeModel PC X z)(rec:X z∈(chartAt Y k).source)
 (ball:chartAt Y k (X z)∈Metric.ball (chartAt Y k k) (A k).d):
 let F:=fun p:E=>originalChargedNativePhaseVector (nativeAngularFlightCoordinates k t r X p)
 ∀u v:E,chartB (A k).A.field (F z) (fderiv ℝ F z u) (fderiv ℝ F z v)=
 genuineIntrinsicMaterialFaraday (actualOriginalChargedElectricScalar A) (actualOriginalChargedMagneticForm A) (r z) (X z)
  (fderiv ℝ t z u) (fderiv ℝ r z u) (mfderiv NativeSpaceTimeModel PC X z u)
  (fderiv ℝ t z v) (fderiv ℝ r z v) (mfderiv NativeSpaceTimeModel PC X z v):=by
 intro F u v
 let F₀:=nativeAngularFlightCoordinates k t r X
 let φ:=genuineCorotatingCoordinateEncoder
 have pp:=the_true_gaussian_receiving_coordinates_of_a_moving_spacetime_mark_read_its_time_radius_and_actual_intrinsic_angular_columns k t r X z ht hr hx rec
 have co:fderiv ℝ F z=φ.comp (fderiv ℝ F₀ z):=(φ.hasFDerivAt.comp z pp.1.hasFDerivAt).fderiv
 obtain ⟨_,reading⟩:=the_native_limiting_electric_scalar_is_smooth_on_its_actual_screen_and_its_full_Faraday_tensor_agrees_with_the_intrinsic_radial_electric_wedge_and_magnetic_area A angular
 rw [co]
 change chartB _ (originalChargedNativePhaseVector _) (originalChargedNativePhaseVector (fderiv ℝ F₀ z u)) (originalChargedNativePhaseVector (fderiv ℝ F₀ z v))=_
 rw [pp.2 u,pp.2 v]
 exact reading k (X z) rec ball (t z) (r z) _ _ _ _ _ _
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_limiting_material_metric_of_any_real_angular_flight_is_the_radial_model_on_its_actual_intrinsic_spacetime_columns
#print axioms EMClassification.C30RSeatEnds.the_same_limiting_material_Faraday_form_of_a_true_angular_flight_is_its_intrinsic_radial_electric_wedge_and_magnetic_form_on_all_four_columns
