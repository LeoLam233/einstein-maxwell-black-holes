import integration_tod3.RestActualNativeSpacetimeTensorPull
import NULL_AREA_PHYSICAL_DIVERGENCE_RECHART_R2
import NULL_AREA_STATIONARY_CONNECTION_MAP_R2
import integration_tod3.RestActualOriginalGraphLapseEquation

/-! The (physical) scalar acceleration divergence transports exactly
through a true regular coordinate change. It will be the single
Jacobi source on the actual original maximal graph. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000

theorem rest_mass_actual_written_metric_right_slot_nondegenerate
    (G : Cov2) (z a b : SpaceTimeModel) (D : IsUnit (G z).det)
    (h : ∀ w : SpaceTimeModel,chartB G z w a=chartB G z w b) : a=b := by
  have row (v : SpaceTimeModel) (i : Ix4) :
      chartB G z (eAxis i) v=((G z).mulVec (fun j=>v j)) i := by
    rw [chartB_eval]
    have E (i j : Ix4) : eAxis i j=if j=i then 1 else 0 := rfl
    simp [E,ite_mul,Matrix.mulVec,dotProduct]
  have eq : (G z).mulVec (fun j=>a j)=(G z).mulVec (fun j=>b j) := by
    funext i
    rw [←row a i,←row b i]
    exact h (eAxis i)
  have inv := congrArg (fun v : Ix4→ℝ=>((G z)⁻¹).mulVec v) eq
  simp only [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ D,Matrix.one_mulVec] at inv
  exact PiLp.ext (fun i=>congrFun inv i)

theorem rest_mass_actual_regular_metric_pull_has_true_connection_map
    (G H : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (U V : Set SpaceTimeModel)
    (Uo : IsOpen U) (Vo : IsOpen V)
    (fC : ContDiffOn ℝ ∞ f U) (fV : MapsTo f U V)
    (gC : ∀ i j,ContDiffOn ℝ ∞ (fun z=>G z i j) U)
    (hC : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) V)
    (gS : ∀ z,(G z).transpose=G z) (hS : ∀ z,(H z).transpose=H z)
    (gD : ∀ z∈U,(G z).det≠0) (hD : ∀ z∈V,(H z).det≠0)
    (pull : EqOn G (actualCoordinatePull f H) U)
    (x : SpaceTimeModel) (hx : x∈U) :
    ConnectionMap G H f x ∧ ∃ J : SpaceTimeModel ≃L[ℝ] SpaceTimeModel,
      J.toContinuousLinearMap=fderiv ℝ f x := by
  have fFull := (fC x hx).contDiffAt (Uo.mem_nhds hx)
  have f₂ := fFull.of_le (by simp : (1+1:WithTop ENat)≤∞)
  have GJ : MetricJetAt G x := fun i j=>((gC i j x hx).contDiffAt (Uo.mem_nhds hx)).differentiableAt (by simp)
  have HJ : MetricJetAt H (f x) :=
    fun i j=>((hC i j (f x) (fV hx)).contDiffAt (Vo.mem_nhds (fV hx))).differentiableAt (by simp)
  have gK := actual_genericChartMetricConnectionAt G U Uo gC
    (fun z i j=>congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A j i) (gS z)) gD x hx
  have hK := actual_genericChartMetricConnectionAt H V Vo hC
    (fun z i j=>congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A j i) (hS z)) hD (f x) (fV hx)
  have wrt : WrittenIsometryAt G H f x := by
    refine ⟨f₂,?_⟩
    filter_upwards [Uo.eventually_mem hx] with y hy
    intro u v
    have fd := ((fC y hy).contDiffAt (Uo.mem_nhds hy)).differentiableAt (by simp)
    have gR := rest_mass_actual_coordinate_pull_reads_arbitrary_tangent_slots f H y fd u v
    change chartB H (f y) (fderiv ℝ f y u) (fderiv ℝ f y v)=chartB G y u v
    rw [←gR]
    simp only [chartB_eval]
    rw [pull hy]
  let L := fderiv ℝ f x
  have sur : Function.Surjective L :=
    rest_mass_actual_lorentz_pull_forces_actual_coordinate_surjectivity H G f x
      (fFull.differentiableAt (by simp)) (pull hx) (gD x hx)
  have inj : Function.Injective L.toLinearMap := LinearMap.injective_iff_surjective.mpr sur
  let J := (LinearEquiv.ofBijective L.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  refine ⟨writtenIsometry_connection_map wrt gK hK GJ (gD x hx) HJ (hD (f x) (fV hx))
    hK.symm sur (fun a b e=>rest_mass_actual_written_metric_right_slot_nondegenerate H (f x) a b
      (isUnit_iff_ne_zero.mpr (hD (f x) (fV hx))) e),J,?_⟩
  ext w i
  rfl

theorem rest_mass_actual_native_normal_accel_force_covaries
    (G H : Cov2) (f n n' : SpaceTimeModel→SpaceTimeModel) (U V : Set SpaceTimeModel)
    (Uo : IsOpen U) (Vo : IsOpen V)
    (fC : ContDiffOn ℝ ∞ f U) (fV : MapsTo f U V)
    (gC : ∀ i j,ContDiffOn ℝ ∞ (fun z=>G z i j) U)
    (hC : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) V)
    (gS : ∀ z,(G z).transpose=G z) (hS : ∀ z,(H z).transpose=H z)
    (gD : ∀ z∈U,(G z).det≠0) (hD : ∀ z∈V,(H z).det≠0)
    (pull : EqOn G (actualCoordinatePull f H) U)
    (nC : ContDiffOn ℝ ∞ n U) (n'C : ContDiffOn ℝ ∞ n' V)
    (normal : ∀ y∈U,n' (f y)=fderiv ℝ f y (n y))
    (x : SpaceTimeModel) (hx : x∈U) :
    let A := fun z=>chartCovariantVectorSlot G n z (n z)
    let B := fun z=>chartCovariantVectorSlot H n' z (n' z)
    chartVectorDivergence H n' (f x)=chartVectorDivergence G n x ∧
      chartVectorDivergence H B (f x)=chartVectorDivergence G A x := by
  let A := fun z=>chartCovariantVectorSlot G n z (n z)
  let B := fun z=>chartCovariantVectorSlot H n' z (n' z)
  have conn (y : SpaceTimeModel) (hy : y∈U) :=
    rest_mass_actual_regular_metric_pull_has_true_connection_map G H f U V Uo Vo
      fC fV gC hC gS hS gD hD pull y hy
  have f₂ (y : SpaceTimeModel) (hy : y∈U) : ContDiffAt ℝ (1+1) f y :=
    ((fC y hy).contDiffAt (Uo.mem_nhds hy)).of_le (by simp)
  have n₂ (y : SpaceTimeModel) (hy : y∈U) : ContDiffAt ℝ (1+1) n y :=
    ((nC y hy).contDiffAt (Uo.mem_nhds hy)).of_le (by simp)
  have m₂ (y : SpaceTimeModel) (hy : y∈V) : ContDiffAt ℝ (1+1) n' y :=
    ((n'C y hy).contDiffAt (Vo.mem_nhds hy)).of_le (by simp)
  have gK (y : SpaceTimeModel) (hy : y∈U) : MetricConnectionAt G y :=
    actual_genericChartMetricConnectionAt G U Uo gC
      (fun z i j=>congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A j i) (gS z)) gD y hy
  have hK (y : SpaceTimeModel) (hy : y∈V) : MetricConnectionAt H y :=
    actual_genericChartMetricConnectionAt H V Vo hC
      (fun z i j=>congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A j i) (hS z)) hD y hy
  have E (y : SpaceTimeModel) (hy : y∈U) :
      n' ∘ f=ᶠ[𝓝 y](fun w=>fderiv ℝ f w (n w)) :=
    (Uo.eventually_mem hy).mono (fun _ h=>normal _ h)
  have coeff (y : SpaceTimeModel) (hy : y∈U) :
      B (f y)=fderiv ℝ f y (A y) := by
    have Z := chartCovariantVectorSlot_rechart (f₂ y hy) (conn y hy).1
      ((n₂ y hy).differentiableAt (by decide))
      ((m₂ (f y) (fV hy)).differentiableAt (by decide)) (E y hy) (n y)
    change chartCovariantVectorSlot H n' (f y) (n' (f y))=_
    rw [normal y hy]
    exact Z
  have AD : DifferentiableAt ℝ A x :=
    (chartCovariantVectorSlot_differentiable G n x (gK x hx)
      ((Uo.eventually_mem hx).mono (fun y hy=>gK y hy)) (n₂ x hx)).clm_apply
        ((n₂ x hx).differentiableAt (by decide))
  have BD : DifferentiableAt ℝ B (f x) :=
    (chartCovariantVectorSlot_differentiable H n' (f x) (hK _ (fV hx))
      ((Vo.eventually_mem (fV hx)).mono (fun y hy=>hK y hy)) (m₂ _ (fV hx))).clm_apply
        ((m₂ _ (fV hx)).differentiableAt (by decide))
  obtain ⟨J,hJ⟩ := (conn x hx).2
  exact ⟨chartVectorDivergence_rechart (f₂ x hx) (conn x hx).1
    ((n₂ x hx).differentiableAt (by decide)) ((m₂ _ (fV hx)).differentiableAt (by decide)) (E x hx) J hJ,
    chartVectorDivergence_rechart (f₂ x hx) (conn x hx).1 AD BD
      ((Uo.eventually_mem hx).mono (fun y hy=>coeff y hy)) J hJ⟩

#print axioms rest_mass_actual_written_metric_right_slot_nondegenerate
#print axioms rest_mass_actual_regular_metric_pull_has_true_connection_map
#print axioms rest_mass_actual_native_normal_accel_force_covaries
end
end EMClassification.Tod3.RestHarmonic
