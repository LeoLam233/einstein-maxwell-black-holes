import integration_tod3.RestActualOriginalGraphLapseEquation
import integration_tod3.RestActualOriginalGraphTimeShear

/-! The vanishing actual original graph K and constant actual
lapse imply that its physical unit normal is parallel, not merely
that the graph is time-symmetric. This is the bridge to the
vacuum local product in the empty-inner-end proof. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford ChartCovariance StationaryRicci Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

private theorem rest_mass_actual_orthonormal_rows_unit
    (G : Cov2) (z : SpaceTimeModel) (e : Ix4→SpaceTimeModel)
    (orth : ∀ i j,chartB G z (e i) (e j)=normDFrame i j) :
    IsUnit (normFrameRows e).det := by
  have gram := norm_frame_gram_from_actual_ortho G z e orth
  have hD : normDFrame.det≠0 := by
    have E := congrArg Matrix.det normDFrame_involution
    rw [Matrix.det_mul,Matrix.det_one] at E
    intro Z
    rw [Z,zero_mul] at E
    exact zero_ne_one E
  apply isUnit_iff_ne_zero.mpr
  intro Z
  have E := congrArg Matrix.det gram
  change (normFrameRows e*G z*(normFrameRows e).transpose).det=normDFrame.det at E
  rw [Matrix.det_mul,Matrix.det_mul,Z,zero_mul,zero_mul] at E
  exact hD E.symm

theorem rest_mass_actual_orthonormal_slots_detect_all_vectors
    (G : Cov2) (z : SpaceTimeModel) (e : Ix4→SpaceTimeModel)
    (G0 : IsUnit (G z).det) (orth : ∀ i j,chartB G z (e i) (e j)=normDFrame i j)
    (u : SpaceTimeModel) (Z : ∀ i,chartB G z (e i) u=0) : u=0 := by
  let P := normFrameRows e
  let a := fun i : Ix4=>u i
  have P0 := rest_mass_actual_orthonormal_rows_unit G z e orth
  have E : P.mulVec ((G z).mulVec a)=0 := by
    funext i
    have D := Z i
    rw [chartB_eval] at D
    change _=(0:ℝ)
    rw [←D]
    simp only [P,a,normFrameRows,Matrix.mulVec,dotProduct,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _=>Finset.sum_congr rfl (fun _ _=>by ring))
  have T := congrArg (fun v=>P⁻¹.mulVec v) E
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ P0,Matrix.one_mulVec,Matrix.mulVec_zero] at T
  have J := congrArg (fun v=>(G z)⁻¹.mulVec v) T
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ G0,Matrix.one_mulVec,Matrix.mulVec_zero] at J
  apply PiLp.ext
  intro i
  exact congrFun J i

theorem rest_mass_actual_orthonormal_slots_detect_linear_map
    (G : Cov2) (z : SpaceTimeModel) (e : Ix4→SpaceTimeModel)
    (orth : ∀ i j,chartB G z (e i) (e j)=normDFrame i j)
    (A : SpaceTimeModel→L[ℝ]SpaceTimeModel) (Z : ∀ i,A (e i)=0) : A=0 := by
  let P := (normFrameRows e).transpose
  have P0 : IsUnit P.det := by
    unfold P
    rw [Matrix.det_transpose]
    exact rest_mass_actual_orthonormal_rows_unit G z e orth
  apply ContinuousLinearMap.ext
  intro u
  let b := P⁻¹.mulVec (fun i : Ix4=>u i)
  have E : P.mulVec b=(fun i : Ix4=>u i) := by
    unfold b
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ P0,Matrix.one_mulVec]
  have B : (∑ i : Ix4,b i • e i)=u := by
    apply PiLp.ext
    intro j
    change (axisRead j) (∑ i : Ix4,b i • e i)=u j
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    rw [←congrFun E j]
    unfold P Matrix.mulVec dotProduct normFrameRows
    exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)
  rw [←B,map_sum]
  simp only [map_smul,Z,smul_zero,Finset.sum_const_zero,_root_.zero_apply]

theorem rest_mass_original_maximal_normal_parallel_of_real_zero_K
    {U : Set SpaceTimeModel} (W : RestActualOriginalMaximalFoliation U)
    (τ : ℝ) (x : SpaceModel) (hx : restTimeWrittenSlice τ x∈U)
    (e : Ix4→SpaceTimeModel) (en : e 0=W.normal (restTimeWrittenSlice τ x))
    (orth : ∀ i j,chartB W.metric (restTimeWrittenSlice τ x) (e i) (e j)=normDFrame i j)
    (N1 : W.spatialLapse τ=ᶠ[𝓝 x](fun _=>(1:ℝ)))
    (K0 : ∀ i j : Ix3,chartB W.metric (restTimeWrittenSlice τ x)
      (chartCovariantVectorSlot W.metric W.normal (restTimeWrittenSlice τ x) (e i.succ)) (e j.succ)=0) :
    chartCovariantVectorSlot W.metric W.normal (restTimeWrittenSlice τ x)=0 := by
  let z := restTimeWrittenSlice τ x
  let A := chartCovariantVectorSlot W.metric W.normal z
  let a := W.acceleration z
  have az : a=0 := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact (W.acceleration_and_symmetry z hx).1
    · change W.acceleration z j.succ=0
      rw [W.spatial_acceleration_true_gradient τ x hx (W.spatialMetric_positive_det τ x hx).ne']
      unfold restMassNativeGradient normCutSpatialPartial
      rw [N1.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).fderiv]
      simp
  have nD := ((W.normalC z hx).contDiffAt (W.O.mem_nhds hx)).differentiableAt (by simp)
  have E (u : SpaceTimeModel) : chartB W.metric z (W.normal z) (A u)=0 :=
    actualUnitNormal_nabla_is_horizontal W.metric W.normal z u (W.connection z hx) nD
      ((W.O.eventually_mem hx).mono (fun y hy=>W.unit y hy))
  apply rest_mass_actual_orthonormal_slots_detect_linear_map W.metric z e orth A
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · rw [en]
    exact az
  · apply rest_mass_actual_orthonormal_slots_detect_all_vectors W.metric z e
      (isUnit_iff_ne_zero.mpr (W.neg z hx).ne) orth
    intro k
    refine Fin.cases ?_ (fun l=>?_) k
    · rw [en]
      exact E (e j.succ)
    · rw [(W.connection z hx).symm]
      exact K0 j l

#print axioms rest_mass_actual_orthonormal_slots_detect_all_vectors
#print axioms rest_mass_actual_orthonormal_slots_detect_linear_map
#print axioms rest_mass_original_maximal_normal_parallel_of_real_zero_K
end
end EMClassification.Tod3.RestHarmonic
