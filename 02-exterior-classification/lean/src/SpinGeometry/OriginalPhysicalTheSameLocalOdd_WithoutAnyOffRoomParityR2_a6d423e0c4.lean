import C30RSeatSpin.OriginalPhysicalTheSameOddFiniteGraphSuppliesItsOwnPhysicalCopyIsometryAndNegativeNormalDeterminantR3

/-! Physical parity is needed only on the genuine signed graph room.
Different total continuations of its original height or ambient tensor
off that room do not enter the doubled atlas or the original spin lift. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford ChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

private theorem actual_finite_local_reflection_matrix (z : SpaceModel) :
    actualSpatialTransferMatrix (fderiv ℝ actualGraphFaceReflect z)=
      Matrix.diagonal actualGraphFaceSign := by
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

private theorem one_actual_original_ambient_reflection_value (G : Cov2)
    (x u v : SpaceTimeModel) (h : actualGraphFaceMetricPull G x=G x) :
    chartB G (actualFaceReflectLinear x) (actualFaceReflectLinear u) (actualFaceReflectLinear v)=chartB G x u v := by
  calc
    _=chartB (actualGraphFaceMetricPull G) x u v := by
      rw [chartB_eval,chartB_eval,actualFaceReflectLinear_reads_same x]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold actualGraphFaceMetricPull
      rw [actualFaceReflectLinear_slot,actualFaceReflectLinear_slot]
      ring
    _=_ := by simp only [chartB_eval,h]

theorem the_true_signed_regular_finite_graph_needs_only_its_actual_open_room_parity_to_pay_the_same_copied_Gram_and_negative_normal_determinant
    {X : Type*} [TopologicalSpace X] (K : ActualSpinMetricDoubleRoom X)
    (ρ : X≃ₜ X)
    (keep : ∀ x∈K.chart.source,ρ x∈K.chart.source)
    (coord : ∀ x∈K.chart.source,K.chart (ρ x)=actualGraphFaceReflect (K.chart x))
    (G : Cov2) (w : SpaceModel→ℝ) :
    let J := actualStationaryGraphWrittenInclusion w
    (∀ y∈K.chart.target,K.gram y=actualStationaryGraphWrittenMetric G w y) →
    (∀ y∈K.chart.target,actualGraphFaceMetricPull G (J y)=G (J y)) →
    (∀ y∈K.chart.target,w (actualGraphFaceReflect y)= -w y) →
    (∀ y∈K.chart.target,DifferentiableAt ℝ w y) →
    ∀ x∈K.chart.source,K.compatibleAt (K.copy ρ) x ∧
      (actualSpatialTransferMatrix
        (fderiv ℝ (K.chart ∘ ρ ∘ K.chart.symm) (K.chart x))).det= -1 := by
  intro J physical iso odd dw x hx
  let y := K.chart x
  let F := (K.copy ρ).chart ∘ K.chart.symm
  let P := actualGraphFaceReflect.toLinearIsometry.toContinuousLinearMap
  have hy : y∈K.chart.target := K.chart.map_source hx
  have hr : actualGraphFaceReflect y∈K.chart.target :=
    (coord x hx) ▸ K.chart.map_source (keep x hx)
  have re : F=ᶠ[𝓝 y] actualGraphFaceReflect := by
    filter_upwards [K.chart.open_target.mem_nhds hy] with u hu
    have a := coord (K.chart.symm u) (K.chart.map_target hu)
    change K.chart (ρ (K.chart.symm u))=actualGraphFaceReflect u
    rwa [K.chart.right_inv hu] at a
  have Jodd (z:SpaceModel) (hz:z∈K.chart.target) :
      J (P z)=actualFaceReflectLinear (J z) := by
    change actualStationaryGraphWrittenInclusion w (actualGraphFaceReflect z)=
      actualFaceReflectLinear (actualStationaryGraphWrittenInclusion w z)
    rw [actualFaceReflectLinear_reads_same]
    unfold actualStationaryGraphWrittenInclusion actualGraphSpacetimeFaceReflect
    rw [actualAxisRepack.apply_symm_apply,odd z hz]
  have move (u:SpaceModel) :
      fderiv ℝ J (P y) (P u)=actualFaceReflectLinear (fderiv ℝ J y u) := by
    have d0 : DifferentiableAt ℝ J y := actualFace_written_graph_inclusion_differentiable w y (dw y hy)
    have d1 : DifferentiableAt ℝ J (P y) := actualFace_written_graph_inclusion_differentiable w (P y) (dw _ hr)
    have lc := d1.hasFDerivAt.comp y P.hasFDerivAt
    have rc := actualFaceReflectLinear.hasFDerivAt.comp y d0.hasFDerivAt
    have localRoom : ∀ᶠ z in 𝓝 y,z∈K.chart.target := K.chart.open_target.mem_nhds hy
    have jg : (J∘P)=ᶠ[𝓝 y] fun z=>actualFaceReflectLinear (J z) :=
      localRoom.mono (fun z hz=>Jodd z hz)
    exact congrArg (fun c : SpaceModel→L[ℝ]SpaceTimeModel=>c u)
      ((lc.congr_of_eventuallyEq jg.symm).unique rc)
  have pair (i j : Ix3) :
      actualStationaryGraphWrittenMetric G w y i j=actualGraphFaceSign i*actualGraphFaceSign j*
        actualStationaryGraphWrittenMetric G w (actualGraphFaceReflect y) i j := by
    have a := one_actual_original_ambient_reflection_value G (J y) (fderiv ℝ J y (endUnitAxis i))
      (fderiv ℝ J y (endUnitAxis j)) (iso y hy)
    rw [←move,←move,←Jodd y hy] at a
    change chartB G (J (actualGraphFaceReflect y)) (fderiv ℝ J (actualGraphFaceReflect y) (P (endUnitAxis i)))
      (fderiv ℝ J (actualGraphFaceReflect y) (P (endUnitAxis j)))=actualStationaryGraphWrittenMetric G w y i j at a
    rw [show P (endUnitAxis i)=actualGraphFaceSign i • endUnitAxis i from actualGraphFaceReflect_axis i,
      show P (endUnitAxis j)=actualGraphFaceSign j • endUnitAxis j from actualGraphFaceReflect_axis j] at a
    simp only [map_smul,_root_.smul_apply,smul_eq_mul] at a
    rw [←a]
    change _=actualGraphFaceSign i*actualGraphFaceSign j*
      chartB G (J (actualGraphFaceReflect y)) (fderiv ℝ J (actualGraphFaceReflect y) (endUnitAxis i))
        (fderiv ℝ J (actualGraphFaceReflect y) (endUnitAxis j))
    ring
  have smooth : ContDiffAt ℝ ∞ actualGraphFaceReflect y := P.contDiff.contDiffAt
  have mat := actual_finite_local_reflection_matrix y
  refine ⟨⟨smooth.congr_of_eventuallyEq re,?_⟩,?_⟩
  · change K.gram y=actualNativeSpatialMetricPull K.gram F y
    ext i j
    unfold actualNativeSpatialMetricPull
    rw [re.fderiv_eq,re.eq_of_nhds,mat,Matrix.diagonal_transpose]
    let A : SpinRealMatrix := K.gram (actualGraphFaceReflect y)
    change K.gram y i j=(Matrix.diagonal actualGraphFaceSign*A*Matrix.diagonal actualGraphFaceSign) i j
    have L := congrArg (fun B : SpinRealMatrix=>B i j) (physical y hy)
    have R := congrArg (fun B : SpinRealMatrix=>B i j) (physical _ hr)
    change A i j=_ at R
    rw [show (Matrix.diagonal actualGraphFaceSign*A*Matrix.diagonal actualGraphFaceSign) i j=
      actualGraphFaceSign i*actualGraphFaceSign j*A i j by
        simp [Matrix.diagonal_mul,Matrix.mul_diagonal] <;> ring,L,R]
    exact pair i j
  · change (actualSpatialTransferMatrix (fderiv ℝ F y)).det= -1
    rw [re.fderiv_eq,mat,Matrix.det_diagonal]
    norm_num [Ix3,actualGraphFaceSign,Fin.prod_univ_succ]

#print axioms the_true_signed_regular_finite_graph_needs_only_its_actual_open_room_parity_to_pay_the_same_copied_Gram_and_negative_normal_determinant
end
end EMClassification.Tod3.SpinEnd
