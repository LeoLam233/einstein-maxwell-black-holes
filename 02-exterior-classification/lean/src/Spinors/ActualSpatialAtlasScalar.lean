import integration_tod3.SpinActualSpatialChartScalar
import integration_tod3.SpinActualNativeEnergyGerms
import integration_tod3.SpinActualFullSignedOverlapLift

/-! Produce the physical Riemannian scalar curvature on the
same original metric atlas. The scalar read used in the spin
identity is continuous and has the same value in every genuine
chart, including a separately generated normal chart. -/
namespace EMClassification.Tod3.SpatialChartCovariance
open Set Filter Function SpinClifford Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000

theorem actual_spatial_written_Jacobian_matches_native
    (f : SpaceModel→SpaceModel) (y : SpaceModel) (df : DifferentiableAt ℝ f y) :
    actualChartJacobian f y=actualSpatialJacobian f y := by
  ext a b
  rw [actual_axis_jacobian _ _ df,actualSpatialJacobian,actual_spatial_transfer_axis]

theorem actual_spatial_scalar_continuous_on_chart
    (g : SpatialCov2) (Ω : Set SpaceModel) (O : IsOpen Ω)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>g y a b) Ω)
    (sym : ∀ y∈Ω,∀ a b,g y a b=g y b a)
    (pos : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (g y) v) :
    ContinuousOn (actualNativeFullScalarCurvature g) Ω := by
  have U (y : SpaceModel) (hy : y∈Ω) : IsUnit (g y).det :=
    actual_native_spin_h_det_unit (g y) (sym y hy) (pos y hy)
  have old (i a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>connectionSlots g y i a b) Ω :=
    actual_native_spin_christoffel_smooth_on_det Ω O g H
      (fun y hy=>isUnit_iff_ne_zero.mp (U y hy)) i a b
  have S (i j a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>actualCurvatureSlots g y i j a b) Ω := by
    unfold actualCurvatureSlots
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.of_apply]
    exact (((actual_normCutSpatialPartial_smoothCoefficients _ Ω O (old j a b) i).sub
      (actual_normCutSpatialPartial_smoothCoefficients _ Ω O (old i a b) j)).add
      (actual_spatial_matrix_mul_smoothOn _ _ Ω (old i) (old j) a b)).sub
      (actual_spatial_matrix_mul_smoothOn _ _ Ω (old j) (old i) a b)
  have G (a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>((g y)⁻¹ : Mat) a b) Ω :=
    actualMatrix_inverse_coefficient_contDiffOn Ω g H
      (fun y hy=>isUnit_iff_ne_zero.mp (U y hy)) a b
  have Q : ContDiffOn ℝ ∞ (fun y=>∑ i : Ix3,∑ j : Ix3,∑ k : Ix3,
      actualCurvatureSlots g y i j i k*((g y)⁻¹ : Mat) k j) Ω := by
    exact ContDiffOn.sum (fun i _=>ContDiffOn.sum (fun j _=>ContDiffOn.sum (fun k _=>(S i j i k).mul (G k j))))
  apply Q.continuousOn.congr
  intro y hy
  unfold actualNativeFullScalarCurvature
  simp only [actual_spatial_curvature_slots_are_original Ω O g y hy H sym pos]

variable {M : Type*} [TopologicalSpace M]

theorem actual_spatial_atlas_scalar_recharts
    (A : ActualSpatialMetricAtlas M)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (p q x : M) (hx : x∈(A.chart p).source∩(A.chart q).source) :
    actualNativeFullScalarCurvature (A.metric p) (A.chart p x)=
      actualNativeFullScalarCurvature (A.metric q) (A.chart q x) := by
  let e := A.chart p
  let e' := A.chart q
  let y := e x
  let F := A.transition p q
  let U : Set SpaceModel := A.spinOverlap p q
  have OU : IsOpen U := (A.spinOverlap p q).isOpen
  have yU : y∈U := by
    refine ⟨e.map_source hx.1,?_⟩
    change e.symm (e x)∈e'.source
    rw [e.left_inv hx.1]
    exact hx.2
  have Fy : F y=e' x := A.transition_reads hx.1
  have mp : MapsTo F U e'.target := fun u hu=>e'.map_source hu.2
  have Jinv (u : SpaceModel) (hu : u∈U) : IsUnit (actualChartJacobian F u).det := by
    let z := e.symm u
    have hz : z∈e.source∩e'.source := ⟨e.map_target hu.1,hu.2⟩
    have eu : e z=u := e.right_inv hu.1
    have D := A.transitionDiff p q z hz
    change DifferentiableAt ℝ F (e z) at D
    rw [eu] at D
    rw [actual_spatial_written_Jacobian_matches_native F u D]
    have E := A.metricTransition p q z hz
    change A.metric p (e z)=actualNativeSpatialMetricPull (A.metric q) F (e z) at E
    rw [eu] at E
    apply isUnit_iff_ne_zero.mpr
    intro n
    have L := congrArg Matrix.det E
    change (A.metric p u).det=((actualSpatialJacobian F u).transpose*A.metric q (F u)*
      actualSpatialJacobian F u).det at L
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,n,zero_mul,zero_mul] at L
    exact (A.metricPositive p u hu.1).ne' L
  have P : A.metric p=ᶠ[𝓝 y] actualCoordinatePull F (A.metric q) := by
    filter_upwards [OU.eventually_mem yU] with u hu
    let z := e.symm u
    have hz : z∈e.source∩e'.source := ⟨e.map_target hu.1,hu.2⟩
    have eu : e z=u := e.right_inv hu.1
    have D := A.transitionDiff p q z hz
    change DifferentiableAt ℝ F (e z) at D
    rw [eu] at D
    have E := A.metricTransition p q z hz
    change A.metric p (e z)=actualNativeSpatialMetricPull (A.metric q) F (e z) at E
    rw [eu] at E
    change A.metric p u=(actualChartJacobian F u).transpose*A.metric q (F u)*actualChartJacobian F u
    rw [actual_spatial_written_Jacobian_matches_native F u D]
    exact E
  rw [actual_native_scalar_curvature_on_same_germ P]
  have K := (actual_spatial_ricci_and_scalar_pull (A.metric q) F U e'.target OU e'.open_target
    (smooth p q) mp Jinv (A.metricSmooth q) (sym q) (pos q) y yU).2
  rw [Fy] at K
  exact K

def actualSpatialAtlasScalarCurvature (A : ActualSpatialMetricAtlas M) (x : M) : ℝ :=
  actualNativeFullScalarCurvature (A.metric x) (A.chart x x)

theorem actual_spatial_atlas_scalar_production
    (A : ActualSpatialMetricAtlas M)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w) :
    Continuous (actualSpatialAtlasScalarCurvature A) ∧
      ∀ p x,x∈(A.chart p).source→actualSpatialAtlasScalarCurvature A x=
        actualNativeFullScalarCurvature (A.metric p) (A.chart p x) := by
  have R (p x : M) (hx : x∈(A.chart p).source) :
      actualSpatialAtlasScalarCurvature A x=actualNativeFullScalarCurvature (A.metric p) (A.chart p x) :=
    actual_spatial_atlas_scalar_recharts A smooth sym pos x p x ⟨A.memSource x,hx⟩
  refine ⟨?_,R⟩
  rw [continuous_iff_continuousAt]
  intro x
  let e := A.chart x
  let y := e x
  have xS := A.memSource x
  have yT := e.map_source xS
  have Ct := actual_spatial_scalar_continuous_on_chart (A.metric x) e.target e.open_target
    (A.metricSmooth x) (fun z hz a b=>congrFun (congrFun (sym x z hz) b) a) (pos x)
  have E := ((Ct.continuousAt (e.open_target.mem_nhds yT))).comp
    (e.continuousOn.continuousAt (e.open_source.mem_nhds xS))
  have g : actualSpatialAtlasScalarCurvature A=ᶠ[𝓝 x]
      (actualNativeFullScalarCurvature (A.metric x) ∘ e) :=
    (e.open_source.eventually_mem xS).mono (fun u hu=>R x u hu)
  exact E.congr_of_eventuallyEq g

#print axioms actual_spatial_scalar_continuous_on_chart
#print axioms actual_spatial_atlas_scalar_recharts
#print axioms actual_spatial_atlas_scalar_production
end
end EMClassification.Tod3.SpatialChartCovariance