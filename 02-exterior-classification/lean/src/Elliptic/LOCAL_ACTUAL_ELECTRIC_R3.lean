import TOD4_ACTUAL_MAXWELL_CLOSED_R3
import TOD4_LOCAL_POINCARE_R2
import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4

/-! A neighborhood potential for the original electric field: local
Poincare is applied to the actual contraction, then pulled back onto
the original spacetime through the true chart differential. -/
namespace EMClassification.Tod4
open Set Function Filter
open scoped Manifold Topology
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actualPhysicalOneCoord_differentiable
    (H : ClassificationInput (M:=M) (S:=S)) (F : MetricField M) (hF : SmoothTwoTensor F)
    (p : M) (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target) :
    DifferentiableAt ℝ (physicalOneCoord F H.T p) x := by
  let V := writtenGenerator H.flow p
  have hV : DifferentiableAt ℝ V x :=
    (actualStationaryTensor_lieClosed H H.g H.metric_stationary H.g_smooth p x hx).1
  have hB : DifferentiableAt ℝ (chartB (coordTensor F p)) x :=
    ((actualChartB_smooth F hF p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hx)).differentiableAt (by simp)
  have he : physicalOneCoord F H.T p =ᶠ[𝓝 x] fun y => chartB (coordTensor F p) y (V y) := by
    let e := extChartAt STModel p
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hx] with y hy
    ext v
    rw [chartB_physical]
    change F (e.symm y) (H.T (e.symm y)) (mfderiv STModel STModel e.symm y v) =
      F (e.symm y) (mfderiv STModel STModel e.symm y (V y)) (mfderiv STModel STModel e.symm y v)
    dsimp only [V]
    rw [writtenGenerator_eq_actual H p y hy,
      physicalTangent_chart_right_inverse p y hy (H.T (e.symm y))]
  exact (hB.clm_apply hV).congr_of_eventuallyEq he

theorem actualPhysicalOneCoord_potential_readback
    (T : (x : M) → TVec x) (F : MetricField M) (p y : M)
    (hy : y ∈ (extChartAt STModel p).source) (f : SpaceTimeModel → ℝ)
    (hf : HasFDerivAt f (physicalOneCoord F T p (extChartAt STModel p y)) (extChartAt STModel p y)) :
    HasMFDerivAt STModel RModel (f ∘ extChartAt STModel p) y (F y (T y)) := by
  let e := extChartAt STModel p
  have hy' : y ∈ (chartAt SpaceTimeModel p).source := by simpa only [extChartAt_source] using hy
  have he := (mdifferentiableAt_extChartAt (I:=STModel) (x:=p) hy').hasMFDerivAt
  have h := hf.hasMFDerivAt.comp y he
  have hJ :
      (physicalOneCoord F T p (e y)).comp (mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e y) =
      F y (T y) := by
    ext v
    change F (e.symm (e y)) (T (e.symm (e y)))
      (mfderiv STModel STModel e.symm (e y)
        (mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e y v)) = F y (T y) v
    rw [physicalTangent_chart_right_inverse_at_source p y hy v, e.left_inv hy]
  change HasMFDerivAt STModel RModel (f ∘ e) y
    ((physicalOneCoord F T p (e y)).comp (mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e y)) at h
  exact hJ ▸ h

/-- Every exterior point admits an actual electric primitive on an open
patch inside the same exterior. This is local, not a new global
vanishing-period hypothesis. -/
theorem actualElectricPrimitive_near
    (H : ClassificationInput (M:=M) (S:=S))
    (D : Set M) (hD : IsOpen D) (p : M) (hp : p ∈ D) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ D ∧
      ∃ f : M → ℝ, ∀ y ∈ U, HasMFDerivAt STModel RModel f y (H.F y (H.T y)) := by
  let e := extChartAt STModel p
  let z := e p
  let W := e.target ∩ e.symm ⁻¹' D
  have hep : p ∈ e.source := mem_extChartAt_source p
  have hz : z ∈ e.target := e.map_source hep
  have hW : IsOpen W :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) hD
  have hzW : z ∈ W := ⟨hz, by change e.symm (e p) ∈ D; rwa [e.left_inv hep]⟩
  have hA : DifferentiableOn ℝ (physicalOneCoord H.F H.T p) W :=
    fun y hy => (actualPhysicalOneCoord_differentiable H H.F H.F_smooth p y hy.1).differentiableWithinAt
  obtain ⟨r,hr,hsub,f,hf⟩ :=
    trueChartPoincare_near (physicalOneCoord H.F H.T p) W hW hA
      (fun y hy => actualClosedContraction_electric H p y hy.1) z hzW
  refine ⟨e.source ∩ e ⁻¹' Metric.ball z r, ?_, ⟨hep, Metric.mem_ball_self hr⟩,
    ?_, f ∘ e, ?_⟩
  · exact (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) Metric.isOpen_ball
  · intro y hy
    have hdy : e.symm (e y) ∈ D := (hsub hy.2).2
    rwa [e.left_inv hy.1] at hdy
  · intro y hy
    exact actualPhysicalOneCoord_potential_readback H.T H.F p y hy.1 f (hf (e y) hy.2)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualPhysicalOneCoord_differentiable
#print axioms EMClassification.Tod4.actualPhysicalOneCoord_potential_readback
#print axioms EMClassification.Tod4.actualElectricPrimitive_near
