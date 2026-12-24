import C30RSeatSpin.OriginalPhysicalTheActualLocalOverlappingFiniteGraphRoomsConstructOnePhysicalDoubledAtlasAndItsOriginalReflection
import TOD4_GRAPH_FACE_ACTUAL_SAME_INDUCED_METRIC_REFLECTION
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The odd graph, in its original signed regular normal coordinate,
supplies both the actual spatial metric relation to its copy and the
orientation of that very same coordinate reflection. No comparison with
a second extension or a separate virtual spacetime point is used. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix MeasureTheory Tod4 SpinClifford
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

private theorem actual_original_finite_spatial_normal_reflection_matrix
    (z : SpaceModel) :
    actualSpatialTransferMatrix (fderiv ℝ actualGraphFaceReflect z)
      =Matrix.diagonal actualGraphFaceSign := by
  let R := actualGraphFaceReflect.toLinearIsometry.toContinuousLinearMap
  have d : fderiv ℝ actualGraphFaceReflect z=R := R.hasFDerivAt.fderiv
  rw [d]
  ext i j
  rw [actual_spatial_transfer_axis,show R (endUnitAxis j)=actualGraphFaceSign j • endUnitAxis j
    from actualGraphFaceReflect_axis j]
  by_cases ij : i=j
  · subst i
    simp [Matrix.diagonal_apply,endUnitAxis]
  · simp [Matrix.diagonal_apply,endUnitAxis,ij,Ne.symm ij]

theorem the_same_odd_physical_graph_is_compatible_with_its_actual_copy_and_its_regular_normal_reversal_has_negative_determinant
    {X : Type*} [TopologicalSpace X] (K : ActualSpinMetricDoubleRoom X)
    (ρ : X≃ₜ X)
    (keep : ∀ x∈K.chart.source,ρ x∈K.chart.source)
    (coord : ∀ x∈K.chart.source,K.chart (ρ x)=actualGraphFaceReflect (K.chart x))
    (G : Cov2) (w : SpaceModel→ℝ)
    (physical : ∀ y∈K.chart.target,K.gram y=actualStationaryGraphWrittenMetric G w y)
    (reflectG : actualGraphFaceMetricPull G=G)
    (odd : ∀ y,w (actualGraphFaceReflect y)= -w y)
    (dw : ∀ y∈K.chart.target,DifferentiableAt ℝ w y) :
    ∀ x∈K.chart.source,K.compatibleAt (K.copy ρ) x ∧
      (actualSpatialTransferMatrix
        (fderiv ℝ (K.chart ∘ ρ ∘ K.chart.symm) (K.chart x))).det= -1 := by
  intro x hx
  let y := K.chart x
  let F := (K.copy ρ).chart ∘ K.chart.symm
  have hy : y∈K.chart.target := K.chart.map_source hx
  have eq : F=ᶠ[𝓝 y] actualGraphFaceReflect := by
    filter_upwards [K.chart.open_target.mem_nhds hy] with u hu
    have a := coord (K.chart.symm u) (K.chart.map_target hu)
    change K.chart (ρ (K.chart.symm u))=actualGraphFaceReflect u
    rwa [K.chart.right_inv hu] at a
  have c : ContDiffAt ℝ ∞ actualGraphFaceReflect y :=
    actualGraphFaceReflect.toLinearIsometry.toContinuousLinearMap.contDiff.contDiffAt
  have hr : actualGraphFaceReflect y∈K.chart.target :=
    (coord x hx) ▸ K.chart.map_source (keep x hx)
  have marked := actual_original_finite_spatial_normal_reflection_matrix y
  have parity := actualFace_true_odd_graph_reflection_preserves_induced_metric
    G w reflectG odd y (dw y hy) (dw _ hr)
  refine ⟨⟨c.congr_of_eventuallyEq eq,?_⟩,?_⟩
  · change K.gram y=actualNativeSpatialMetricPull K.gram F y
    ext i j
    unfold actualNativeSpatialMetricPull
    rw [eq.fderiv_eq,eq.eq_of_nhds,marked,Matrix.diagonal_transpose]
    let H : SpinRealMatrix := K.gram (actualGraphFaceReflect y)
    have lhs : K.gram y i j=actualStationaryGraphWrittenMetric G w y i j :=
      congrArg (fun A : SpinRealMatrix=>A i j) (physical y hy)
    have rhs : H i j=actualStationaryGraphWrittenMetric G w (actualGraphFaceReflect y) i j :=
      congrArg (fun A : SpinRealMatrix=>A i j) (physical _ hr)
    have slice (M : SpinRealMatrix) :
        (Matrix.diagonal actualGraphFaceSign*M*Matrix.diagonal actualGraphFaceSign) i j
          =actualGraphFaceSign i*actualGraphFaceSign j*M i j := by
      simp [Matrix.diagonal_mul,Matrix.mul_diagonal] <;> ring
    change K.gram y i j=(Matrix.diagonal actualGraphFaceSign*H*Matrix.diagonal actualGraphFaceSign) i j
    rw [slice H, lhs, rhs]
    exact parity i j
  · change (actualSpatialTransferMatrix (fderiv ℝ F y)).det= -1
    rw [eq.fderiv_eq,marked,Matrix.det_diagonal]
    norm_num [Ix3,actualGraphFaceSign,Fin.prod_univ_succ]

private theorem actual_original_regular_normal_coordinate_plane_has_zero_three_volume :
    (volume : Measure SpaceModel) {u | u 0=0}=0 := by
  let Z : Set (Ix3→ℝ) := {u | u 0=0}
  have zM : MeasurableSet Z := by
    have ev : Continuous (fun u : Ix3→ℝ=>u 0) := continuous_apply (0:Ix3)
    exact (isClosed_eq ev continuous_const).measurableSet
  let P : SpaceModel→(Ix3→ℝ) := WithLp.ofLp
  have hp : MeasurePreserving P (volume : Measure SpaceModel) (volume : Measure (Ix3→ℝ)) :=
    PiLp.volume_preserving_ofLp Ix3
  change (volume : Measure SpaceModel) (P ⁻¹' Z)=0
  rw [←Measure.map_apply hp.measurable zM,hp.map_eq,volume_pi]
  exact Measure.pi_hyperplane (fun _ : Ix3=>(volume : Measure ℝ)) 0 0

theorem the_actual_genuine_finite_seam_is_null_under_its_own_measured_metric_using_only_its_real_regular_normal_charts
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [Nonempty X] [SecondCountableTopology X] {L : Type*} [Fintype L]
    (A : ActualSpatialMetricAtlas X) (s : X→ℝ) (sc : Continuous s) (p : L→X)
    (cover : {x : X | s x=0}⊆⋃ i,(A.chart (p i)).source)
    (written : ∀ i x,x∈(A.chart (p i)).source→s x=0→A.chart (p i) x 0=0) :
    A.volume {x : X | s x=0}=0 := by
  let Z : Set X := {x | s x=0}
  let B (i : L) := (A.chart (p i)).source∩Z
  have all : Z⊆⋃ i,B i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover hx)
    exact mem_iUnion.mpr ⟨i,hi,hx⟩
  have zm : MeasurableSet Z := (isClosed_eq sc continuous_const).measurableSet
  have null (i : L) : A.volume (B i)=0 := by
    have m : MeasurableSet (B i) := (A.chart (p i)).open_source.measurableSet.inter zm
    rw [A.actual_spatial_volume_read_in_writing (p i) m inter_subset_left]
    refine withDensity_absolutelyContinuous _ _ (measure_mono_null ?_
      actual_original_regular_normal_coordinate_plane_has_zero_three_volume)
    rintro _ ⟨x,hx,rfl⟩
    exact written i x hx.1 hx.2
  have le : A.volume Z≤0 := (measure_mono all).trans (by
    simpa only [null,tsum_zero] using measure_iUnion_le (μ:=A.volume) B)
  exact le_antisymm le bot_le

#print axioms the_same_odd_physical_graph_is_compatible_with_its_actual_copy_and_its_regular_normal_reversal_has_negative_determinant
#print axioms the_actual_genuine_finite_seam_is_null_under_its_own_measured_metric_using_only_its_real_regular_normal_charts
end
end EMClassification.Tod3.SpinEnd
