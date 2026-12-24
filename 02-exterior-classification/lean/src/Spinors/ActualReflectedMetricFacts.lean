import integration_tod3.SpinActualSpatialAtlasScalar
import integration_tod3.SpinActualPhysicalReflectionVolume

/-! All metric-derived data of the actual double are reflected by
one and the same physical isometry. The diffeomorphism and metric
pull come from the signed physical collars. This wrapper supplies
scalar curvature and volume without making a matter-field claim. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Matrix Tod4 SpatialChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {M : Type*} [TopologicalSpace M]

def ActualSpatialMetricAtlas.isometryWrittenOverlap (A : ActualSpatialMetricAtlas M)
    (ρ : M≃ₜ M) (p q : M) : Set SpaceModel :=
  (A.chart p).target∩(ρ ∘ (A.chart p).symm) ⁻¹' (A.chart q).source

theorem ActualSpatialMetricAtlas.isometryWrittenOverlap_open (A : ActualSpatialMetricAtlas M)
    (ρ : M≃ₜ M) (p q : M) :
    IsOpen (A.isometryWrittenOverlap ρ p q) :=
  (ρ.continuous.comp_continuousOn (A.chart p).symm.continuousOn).isOpen_inter_preimage
    (A.chart p).open_target (A.chart q).open_source

structure ActualNativeSpatialIsometry (A : ActualSpatialMetricAtlas M) (ρ : M≃ₜ M) : Prop where
  chartSmooth : ∀ p q,ContDiffOn ℝ ∞ (A.chart q ∘ ρ ∘ (A.chart p).symm)
    (A.isometryWrittenOverlap ρ p q)
  chartMetric : ∀ p q x,x∈(A.chart p).source→ρ x∈(A.chart q).source→
    A.metric p (A.chart p x)=
      actualNativeSpatialMetricPull (A.metric q) (A.chart q ∘ ρ ∘ (A.chart p).symm) (A.chart p x)

theorem ActualNativeSpatialIsometry.actual_written_regular
    {A : ActualSpatialMetricAtlas M} {ρ : M≃ₜ M} (H : ActualNativeSpatialIsometry A ρ)
    (p q x : M) (xp : x∈(A.chart p).source) (xq : ρ x∈(A.chart q).source) :
    DifferentiableAt ℝ (A.chart q ∘ ρ ∘ (A.chart p).symm) (A.chart p x) := by
  let e := A.chart p
  have hy : e x∈A.isometryWrittenOverlap ρ p q := by
    refine ⟨e.map_source xp,?_⟩
    change ρ (e.symm (e x))∈(A.chart q).source
    rwa [e.left_inv xp]
  exact (((H.chartSmooth p q) _ hy).contDiffAt
    ((A.isometryWrittenOverlap_open ρ p q).mem_nhds hy)).differentiableAt (by simp)

theorem ActualNativeSpatialIsometry.actual_same_reflected_scalar
    {A : ActualSpatialMetricAtlas M} {ρ : M≃ₜ M} (H : ActualNativeSpatialIsometry A ρ)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (p q x : M) (xp : x∈(A.chart p).source) (xq : ρ x∈(A.chart q).source) :
    actualNativeFullScalarCurvature (A.metric p) (A.chart p x)=
      actualNativeFullScalarCurvature (A.metric q) (A.chart q (ρ x)) := by
  let e := A.chart p
  let e' := A.chart q
  let y := e x
  let f := e' ∘ ρ ∘ e.symm
  let U := A.isometryWrittenOverlap ρ p q
  have Uo : IsOpen U := A.isometryWrittenOverlap_open ρ p q
  have yU : y∈U := by
    refine ⟨e.map_source xp,?_⟩
    change ρ (e.symm (e x))∈e'.source
    rwa [e.left_inv xp]
  have fy : f y=e' (ρ x) := by
    change e' (ρ (e.symm (e x)))=e' (ρ x)
    rw [e.left_inv xp]
  have mp : MapsTo f U e'.target := fun u hu=>e'.map_source hu.2
  have read (u : SpaceModel) (hu : u∈U) :
      A.metric p u=actualCoordinatePull f (A.metric q) u := by
    let z := e.symm u
    have eu : e z=u := e.right_inv hu.1
    have hd : DifferentiableAt ℝ f u := by
      have J := H.actual_written_regular p q z (e.map_target hu.1) hu.2
      rwa [show A.chart p z=u from eu] at J
    have E := H.chartMetric p q z (e.map_target hu.1) hu.2
    rw [show A.chart p z=u from eu] at E
    change A.metric p u=(actualChartJacobian f u).transpose*A.metric q (f u)*actualChartJacobian f u
    rw [actual_spatial_written_Jacobian_matches_native f u hd]
    exact E
  have inv (u : SpaceModel) (hu : u∈U) : IsUnit (actualChartJacobian f u).det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have S := congrArg Matrix.det (read u hu)
    change (A.metric p u).det=((actualChartJacobian f u).transpose*A.metric q (f u)*actualChartJacobian f u).det at S
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,h,zero_mul,zero_mul] at S
    exact (A.metricPositive p u hu.1).ne' S
  have germ : A.metric p=ᶠ[𝓝 y]actualCoordinatePull f (A.metric q) :=
    (Uo.eventually_mem yU).mono read
  change actualNativeFullScalarCurvature (A.metric p) y=_
  rw [actual_native_scalar_curvature_on_same_germ germ]
  have S := (actual_spatial_ricci_and_scalar_pull (A.metric q) f U e'.target Uo e'.open_target
    (H.chartSmooth p q) mp inv (A.metricSmooth q) (sym q) (pos q) y yU).2
  rwa [fy] at S

theorem ActualNativeSpatialIsometry.actual_own_scalar_is_reflected_metric_invariant
    {A : ActualSpatialMetricAtlas M} {ρ : M≃ₜ M} (H : ActualNativeSpatialIsometry A ρ)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (x : M) :
    actualSpatialAtlasScalarCurvature A (ρ x)=actualSpatialAtlasScalarCurvature A x :=
  (H.actual_same_reflected_scalar sym pos x (ρ x) x (A.memSource x) (A.memSource (ρ x))).symm

variable [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]

theorem ActualNativeSpatialIsometry.actual_reflection_preserves_own_physical_volume
    {A : ActualSpatialMetricAtlas M} {ρ : M≃ₜ M} (H : ActualNativeSpatialIsometry A ρ) :
    MeasurePreserving ρ A.volume A.volume :=
  A.actual_global_same_metric_isometry_preserves_true_volume ρ H.actual_written_regular H.chartMetric

#print axioms ActualNativeSpatialIsometry.actual_own_scalar_is_reflected_metric_invariant
#print axioms ActualNativeSpatialIsometry.actual_reflection_preserves_own_physical_volume
end
end EMClassification.Tod3.SpinClifford