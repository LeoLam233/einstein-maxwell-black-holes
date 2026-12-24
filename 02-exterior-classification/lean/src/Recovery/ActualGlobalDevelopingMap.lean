import integration_tod3.RecoveryActualParallelCoframeBook
import integration_tod3.RecoveryActualDevelopingDifferential

/-! The oriented coframe of the real conformal section integrates to
one global developing map. Its local coordinate Jacobian is that same
coframe, so the local isometry and local inverse are derivatives of
the actual mapped points, not separately assumed fields. -/
namespace EMClassification.Tod3.Recovery
open Set Filter SpinClifford PairedGeometry
open scoped Manifold Topology ContDiff BigOperators
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M]
  [IsManifold CutModel 1 M]
 
theorem trueSpatialChart_right_inverse_derivative (p : M) (z : SpaceModel)
    (hz : z∈(extChartAt CutModel p).target) :
    let e := extChartAt CutModel p
    (mfderiv CutModel (𝓘(ℝ,SpaceModel)) e (e.symm z)).comp
      (mfderiv (𝓘(ℝ,SpaceModel)) CutModel e.symm z)=ContinuousLinearMap.id ℝ SpaceModel := by
  dsimp only
  let e := extChartAt CutModel p
  have hs := e.map_target hz
  have H := mdifferentiableAt_extChartAt (I:=CutModel) (x:=p)
    (show e.symm z∈(chartAt SpaceModel p).source by simpa only [e,extChartAt_source] using hs)
  have S := mdifferentiableWithinAt_extChartAt_symm (I:=CutModel) (x:=p) hz
  rw [show Set.range CutModel=Set.univ by simp [CutModel],mdifferentiableWithinAt_univ] at S
  have T := H.hasMFDerivAt.comp z S.hasMFDerivAt
  have eq : (fun y=>e (e.symm y))=ᶠ[𝓝 z] id := by
    have t : ∀ᶠ y in 𝓝 z,y∈e.target := (isOpen_extChartAt_target p).mem_nhds hz
    exact t.mono (fun y hy=>e.right_inv hy)
  have P := (T.congr_of_eventuallyEq eq.symm).mfderiv
  rw [mfderiv_id] at P
  exact P.symm
 
theorem ActualParallelPhysicalSpinBook.primitive_reads_in_original_chart {D : Set M}
    (A : ActualParallelPhysicalSpinBook D) (f : Ix3→M→ℝ)
    (H : ∀ x∈D,∀ a,HasMFDerivAt CutModel RModel (f a) x (A.coframe a x))
    (p : M) (z : SpaceModel)
    (hz : z∈(extChartAt CutModel p).target ∩ (extChartAt CutModel p).symm ⁻¹' D)
    (a : Ix3) :
    HasFDerivAt (fun y=>f a ((extChartAt CutModel p).symm y))
      (actualNativeSpatialRow (A.writtenCoframe p z) a) z := by
  let e := extChartAt CutModel p
  let x := e.symm z
  have S := mdifferentiableWithinAt_extChartAt_symm (I:=CutModel) (x:=p) hz.1
  rw [show Set.range CutModel=Set.univ by simp [CutModel],mdifferentiableWithinAt_univ] at S
  have Hc : A.coframe a x=A.readRow p x a :=
    A.sameReadRow x p x hz.2 (mem_extChartAt_source x) (e.map_target hz.1) a
  have P := ((H x hz.2 a).comp z S.hasMFDerivAt).hasFDerivAt
  rw [Hc] at P
  have I := trueSpatialChart_right_inverse_derivative p z hz.1
  have W : (A.readRow p x a).comp (mfderiv (𝓘(ℝ,SpaceModel)) CutModel e.symm z)=
      actualNativeSpatialRow (A.writtenCoframe p z) a := by
    apply ContinuousLinearMap.ext
    intro v
    have J := congrArg (fun L : SpaceModel→L[ℝ]SpaceModel=>L v) I
    change (mfderiv CutModel (𝓘(ℝ,SpaceModel)) e x)
      (mfderiv (𝓘(ℝ,SpaceModel)) CutModel e.symm z v)=v at J
    change actualNativeSpatialRow (A.writtenCoframe p (e x)) a
      ((mfderiv CutModel (𝓘(ℝ,SpaceModel)) e x)
        (mfderiv (𝓘(ℝ,SpaceModel)) CutModel e.symm z v))=_
    rw [J,e.right_inv hz.1]
    rfl
  change HasFDerivAt (fun y=>f a (e.symm y))
    ((A.readRow p x a).comp (mfderiv (𝓘(ℝ,SpaceModel)) CutModel e.symm z)) z at P
  exact W ▸ P
 
theorem actual_native_recovery_contDiff_of_given_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set E) (O : IsOpen U) (f : E→F) (A : E→E→L[ℝ]F)
    (H : ∀ x∈U,HasFDerivAt f (A x) x) (C : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ f U := by
  apply contDiffOn_infty.mpr
  intro n
  cases n with
  | zero =>
    have R : ContinuousOn f U := fun x hx=>(H x hx).continuousAt.continuousWithinAt
    simpa only [Nat.cast_zero,contDiffOn_zero] using R
  | succ k =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen O]
    refine ⟨fun x hx=>(H x hx).differentiableAt.differentiableWithinAt,?_,?_⟩
    · simp
    · exact (C.of_le (by simp)).congr (fun x hx=>(H x hx).fderiv)

theorem ActualParallelPhysicalSpinBook.one_global_developing_map {D : Set M}
    (OD : IsOpen D) [LocallyPathConnectedSpace D] [SimplyConnectedSpace D]
    (b : D) (A : ActualParallelPhysicalSpinBook D) :
    ∃ Y : M→SpaceModel,∀ p : M,
      let e := extChartAt CutModel p
      let U := e.target ∩ e.symm ⁻¹' D
      ContDiffOn ℝ ∞ (Y ∘ e.symm) U ∧
        ∀ z∈U,HasFDerivAt (Y ∘ e.symm) (actualNativeCoframeVector (A.writtenCoframe p z)) z ∧
          (actualSpatialTransferMatrix (fderiv ℝ (Y ∘ e.symm) z)).det>0 ∧
          (∀ v w : SpaceModel,
            endMatrixPair (1:SpinRealMatrix) (fderiv ℝ (Y ∘ e.symm) z v)
              (fderiv ℝ (Y ∘ e.symm) z w)=endMatrixPair (A.metric p z) v w) := by
  obtain ⟨f,hf⟩ := A.coframe_primitive OD b
  refine ⟨actualNativeDevelopingVector f,?_⟩
  intro p
  let e := extChartAt CutModel p
  let U := e.target ∩ e.symm ⁻¹' D
  let W : SpatialCov2 := A.writtenCoframe p
  let g : Ix3→SpaceModel→ℝ := fun a y=>f a (e.symm y)
  have O : IsOpen U := (continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) OD
  have ft (z : SpaceModel) (hz : z∈U) (a : Ix3) :
      HasFDerivAt (g a) (actualNativeSpatialRow (W z) a) z :=
    A.primitive_reads_in_original_chart f hf p z hz a
  have WS (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>W y i j) U :=
    actual_native_parallel_spin_coframe_smooth U (A.metric p) (A.spinor p) (A.smoothMetric p)
      (A.symMetric p) (A.posMetric p) (A.smoothSpinor p) i j
  have rt (a : Ix3) : ContDiffOn ℝ ∞ (fun y=>actualNativeSpatialRow (W y) a) U := by
    unfold actualNativeSpatialRow
    exact ContDiffOn.sum (fun j _=>(WS a j).smul_const _)
  have rg (a : Ix3) : ContDiffOn ℝ ∞ (g a) U :=
    actual_native_recovery_contDiff_of_given_fderiv U O _ _ (fun z hz=>ft z hz a) (rt a)
  change ContDiffOn ℝ ∞ (actualNativeDevelopingVector g) U ∧ _
  refine ⟨?_,?_⟩
  · unfold actualNativeDevelopingVector
    exact ContDiffOn.sum (fun a _=>(rg a).smul_const (endUnitAxis a))
  · intro z hz
    have F := actual_native_developing_map_has_exact_derivative g z (W z) (ft z hz)
    change HasFDerivAt (actualNativeDevelopingVector g) (actualNativeCoframeVector (W z)) z ∧ _
    refine ⟨F,?_,?_⟩
    · change 0<(actualSpatialTransferMatrix (fderiv ℝ (actualNativeDevelopingVector g) z)).det
      rw [F.fderiv,actual_native_coframe_vector_writes_matrix]
      exact (actual_native_parallel_spin_coframe_metric_and_orientation (A.metric p)
        (A.spinor p) z (A.symMetric p z hz) (A.posMetric p z hz) (A.normalized p z hz)).2
    · intro v w
      change endMatrixPair (1:SpinRealMatrix) (fderiv ℝ (actualNativeDevelopingVector g) z v)
        (fderiv ℝ (actualNativeDevelopingVector g) z w)=_
      rw [F.fderiv]
      exact actual_native_developing_coframe_local_isometry (W z) (A.metric p z)
        (actual_native_parallel_spin_coframe_metric_and_orientation (A.metric p)
          (A.spinor p) z (A.symMetric p z hz) (A.posMetric p z hz) (A.normalized p z hz)).1 v w
 
#print axioms trueSpatialChart_right_inverse_derivative
#print axioms ActualParallelPhysicalSpinBook.primitive_reads_in_original_chart
#print axioms ActualParallelPhysicalSpinBook.one_global_developing_map
end
end EMClassification.Tod3.Recovery
