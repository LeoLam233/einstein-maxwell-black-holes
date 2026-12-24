import integration_tod3.RecoveryActualFlatChartWithCenter
import integration_tod3.SpinActualSpatialCoordinateConnectionBase

/-! Physical spin local flattening retains the original nondegenerate chart
on *both* sides: the original metric in the forward Jacobian and the inverse
pullback of that very metric. The local spin used by different centers may
differ. These are the data needed for genuine unmarked flat development. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry SpatialChartCovariance RestHarmonic
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 14800000

theorem actual_recovery_two_sided_Euclidean_patch_of_physical_parallel_spin
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (q : SpaceModel→Spin)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω)
    (S : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (Q : ∀ a,ContDiffOn ℝ ∞ (fun y=>q y a) Ω)
    (unit : ∀ y∈Ω,sqSpin (q y)=1)
    (par : ∀ y∈Ω,∀ i,actualNativeSpinCov h i q y=0)
    (x : SpaceModel) (hx : x∈Ω) :
    ∃ L : OpenPartialHomeomorph SpaceModel SpaceModel, x∈L.source ∧ L.source⊆Ω ∧
      (∀ z∈L.source,ContDiffAt ℝ ∞ L z ∧
        (actualNativeSpatialJacobian L z).transpose*actualNativeSpatialJacobian L z=h z) ∧
      (∀ z∈L.target,ContDiffAt ℝ ∞ L.symm z ∧
        actualNativeSpatialMetricPull h L.symm z=1) := by
  obtain ⟨r,r0,sub,f,ff⟩ :=
    actual_native_parallel_spin_coframe_local_primitives Ω O h q H S P Q par x hx
  let V := Metric.ball x r
  let Y := actualNativeDevelopingVector f
  let C := actualNativeParallelSpinCoframe h q
  have xx : x∈V := Metric.mem_ball_self r0
  have D (z : SpaceModel) (hz : z∈V) : HasFDerivAt Y (actualNativeCoframeVector (C z)) z :=
    actual_native_developing_map_has_exact_derivative f z (C z) (ff z hz)
  have Cs (a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>C y a b) V :=
    (actual_native_parallel_spin_coframe_smooth Ω h q H S P Q a b).mono sub
  have Ys : ContDiffOn ℝ ∞ Y V := by
    have row (a : Ix3) : ContDiffOn ℝ ∞ (fun y=>actualNativeSpatialRow (C y) a) V := by
      unfold actualNativeSpatialRow
      exact ContDiffOn.sum (fun j _=>(Cs a j).smul_const _)
    have fs (a : Ix3) : ContDiffOn ℝ ∞ (f a) V :=
      actual_native_recovery_contDiff_of_given_fderiv V Metric.isOpen_ball _ _
        (fun z hz=>ff z hz a) (row a)
    unfold Y actualNativeDevelopingVector
    exact ContDiffOn.sum fun a _=>(fs a).smul_const (endUnitAxis a)
  have Cg (z : SpaceModel) (hz : z∈V) : (C z).transpose*C z=h z ∧ 0<(C z).det :=
    actual_native_parallel_spin_coframe_metric_and_orientation h q z (S z (sub hz)) (P z (sub hz))
      (unit z (sub hz))
  obtain ⟨K,Kx,Ky,Ke,_⟩ := actual_native_developing_local_inverse Y x (C x) (D x xx)
    ((Ys x xx).contDiffAt (Metric.isOpen_ball.mem_nhds xx))
    (isUnit_iff_ne_zero.mpr (Cg x xx).2.ne')
  let W := K.target∩K.symm ⁻¹' V
  have ws (y : SpaceModel) (hy : y∈W) : ContDiffAt ℝ ∞ K.symm y := by
    let z := K.symm y
    let L : SpaceModel≃L[ℝ]SpaceModel :=
      (LinearEquiv.ofBijective (actualNativeCoframeVector (C z)).toLinearMap
        (actual_native_developing_coframe_bijective (C z)
          (isUnit_iff_ne_zero.mpr (Cg z hy.2).2.ne'))).toContinuousLinearEquiv
    have eq : Y ∘ K.symm=ᶠ[𝓝 y]id := (K.open_target.eventually_mem hy.1).mono fun w hw=>by
      change Y (K.symm w)=w
      rw [←Ke,K.right_inv hw]
    exact rest_mass_actual_continuous_true_local_inverse_germ Y K.symm id y L
      ((Ys z hy.2).contDiffAt (Metric.isOpen_ball.mem_nhds hy.2)) (D z hy.2)
      (K.symm.continuousOn.continuousAt (K.open_target.mem_nhds hy.1)) contDiffAt_id eq
  have Sinv : ∀ y∈W,actualCoordinatePull K.symm h y=1 := by
    intro y hy
    let z := K.symm y
    let J := fderiv ℝ K.symm y
    have eq : Y ∘ K.symm=ᶠ[𝓝 y]id := (K.open_target.eventually_mem hy.1).mono fun w hw=>by
      change Y (K.symm w)=w
      rw [←Ke,K.right_inv hw]
    have sr := ((D z hy.2).comp y ((ws y hy).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq eq.symm
    have cj : (actualNativeCoframeVector (C z)).comp J=ContinuousLinearMap.id ℝ SpaceModel :=
      sr.fderiv.symm.trans (fderiv_id (𝕜:=ℝ) (x:=y))
    have cjv (v : SpaceModel) : actualNativeCoframeVector (C z) (J v)=v :=
      congrArg (fun L : SpaceModel→L[ℝ]SpaceModel=>L v) cj
    let A := actualChartJacobian K.symm y
    have ax (a b : Ix3) : A a b=(J (endUnitAxis b)) a :=
      actual_axis_jacobian K.symm y ((ws y hy).differentiableAt (by simp)) a b
    have p : C z*A=1 := by
      ext a b
      have E := congrArg (fun v : SpaceModel=>v a) (cjv (endUnitAxis b))
      change actualNativeCoframeVector (C z) (J (endUnitAxis b)) a=(endUnitAxis b) a at E
      rw [actual_native_coframe_vector_component] at E
      rw [Matrix.mul_apply]
      simp_rw [ax]
      have R : actualNativeSpatialRow (C z) a (J (endUnitAxis b))=
          ∑ i : Ix3,C z a i*(J (endUnitAxis b)) i := by
        simp only [actualNativeSpatialRow,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
        rfl
      rw [←R,E]
      rw [Matrix.one_apply]
      change (if b=a then (1:ℝ) else 0)=(if a=b then (1:ℝ) else 0)
      by_cases E : a=b
      · simp [E]
      · simp [E,Ne.symm E]
    change A.transpose*h z*A=1
    rw [←(Cg z hy.2).1]
    calc
      _=(C z*A).transpose*(C z*A) := by simp only [Matrix.transpose_mul]; noncomm_ring
      _=1 := by rw [p,Matrix.transpose_one,one_mul]
  let L := K.restrOpen V Metric.isOpen_ball
  refine ⟨L,⟨Kx,xx⟩,fun z hz=>sub hz.2,?_,?_⟩
  · intro z hz
    have fs : ContDiffAt ℝ ∞ Y z := (Ys z hz.2).contDiffAt (Metric.isOpen_ball.mem_nhds hz.2)
    have κ : actualNativeSpatialJacobian K z=C z := by
      change actualSpatialTransferMatrix (fderiv ℝ (K : SpaceModel→SpaceModel) z)=C z
      rw [Ke,(D z hz.2).fderiv,actual_native_coframe_vector_writes_matrix]
    refine ⟨?_,?_⟩
    · change ContDiffAt ℝ ∞ (K : SpaceModel→SpaceModel) z
      rwa [Ke]
    · change (actualNativeSpatialJacobian K z).transpose*actualNativeSpatialJacobian K z=h z
      rw [κ]
      exact (Cg z hz.2).1
  · intro y hy
    have w : y∈W := hy
    refine ⟨ws y w,?_⟩
    have e : actualNativeSpatialJacobian K.symm y=actualChartJacobian K.symm y := by
      ext a b
      rw [actual_native_spatial_Jacobian_slot _ _ ((ws y w).differentiableAt (by simp))]
      rfl
    change (actualNativeSpatialJacobian K.symm y).transpose*h (K.symm y)*actualNativeSpatialJacobian K.symm y=1
    rw [e]
    exact Sinv y w

#print axioms actual_recovery_two_sided_Euclidean_patch_of_physical_parallel_spin
end
end EMClassification.Tod3.Recovery
