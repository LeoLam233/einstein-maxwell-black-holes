import C30RSeatEndsTheRealEightChargedHorizonFieldsGenerateTheirOwnFinitePositiveAngularMeasureOnExactlyTheirSmallPhysicalGaussianRoomsR3
import C30RTod5OneActualSmoothAngularScalarHasItsOwnRaisedStationaryDriftVectorInAllTheSameChargedGaussianRoomsR2
import C30RTod5TheSameActualMeasuredCompactAngularBodyHasItsOwnInjectiveSmoothTrialSpaceInsideTheTruePhysicalL2R2
import C30RTod5TheSameMeasuredAngularMetricPaysItsActualWrittenDensityAndFullOpenSupportOnItsOwnCarrierR4

namespace EMClassification.Tod4
open C30RSeatEnds WedgeEdge Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "D" => SpaceTimeModel
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "IE" => 𝓘(ℝ,LabelPlane)

variable {M S:Type*} [TopologicalSpace M][ChartedSpace D M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {Y:Type*} [TopologicalSpace Y][T2Space Y][CompactSpace Y][Nonempty Y][SecondCountableTopology Y]
 [MeasurableSpace Y][BorelSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]
local notation "E₀" => (c30rTod5ActualSmoothAngularTrialFunctions (Y:=Y))

structure C30RTod5ActualChargedMeasuredTrialBook
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}
    (A:(i:Y)→OriginalNativeChargedHorizonRoom H j i) where
  B : ActualOriginalAngleMetricAtlas Y
  μ : Measure Y
  finite : IsFiniteMeasure μ
  openPositive : μ.IsOpenPosMeasure
  chart : ∀i,B.chart i=c30rTod5PhysicalConvexAngularChart i ⟨Metric.ball (chartAt Ω i i) (A i).d,Metric.isOpen_ball⟩
  target : ∀i z,z∈(B.chart i).target↔c30rTod5ReadSameProductAngle z∈Metric.ball (chartAt Ω i i) (A i).d
  density : ∀i z,z∈(B.chart i).target→
    B.realDensity i z=actualNHScreenDensity (A i).A.a (A i).A.b (A i).A.c
      (chargedGaussianAngleInjection (c30rTod5ReadSameProductAngle z)) ∧ 0<B.realDensity i z
  forward : ∀i,ContMDiffOn I₂ IE ∞ (B.chart i) (B.chart i).source
  inverse : ∀i,ContMDiffOn IE I₂ ∞ (B.chart i).symm (B.chart i).target
  area : ∀i,μ.restrict (B.chart i).source=(B.localMeasure i).restrict (B.chart i).source
  current : E₀→∀x:Y,TangentSpace I₂ x
  currentRead : ∀u:E₀,∀i x,x∈(chartAt Ω i).source→(chartAt Ω i) x∈Metric.ball (chartAt Ω i i) (A i).d→
      mfderiv I₂ I₂ (chartAt Ω i) x (current u x)=
      chargedNativePhysicalDriftVector (A i).A (u.val∘(chartAt Ω i).symm) ((chartAt Ω i) x)

/-- The physical measure and all original currents are attached to one
given charged Gaussian family. Neither the angle nor the stationary
material fields are reselected in the analytic problem. -/
theorem c30rTod5_the_same_actual_charged_horizon_produces_its_full_support_angular_measure_and_every_actual_trial_current
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i):
    Nonempty (C30RTod5ActualChargedMeasuredTrialBook A) := by
  classical
  obtain ⟨B,chart,_,target,density,fw,bk,μ,μf,read⟩:=
    the_written_nonnegative_flux_of_one_genuine_charged_horizon_may_use_a_single_finite_measure_from_its_own_complete_family_of_original_screen_cells A
  rw [←chart] at target density fw bk read
  have p':∀i z,z∈(B.chart i).target→0<B.realDensity i z:=fun i z h=>(density i z h).2
  have positive:μ.IsOpenPosMeasure:=⟨fun U Uo U₀=>
    (c30rTod5_the_one_original_angular_measure_is_positive_on_every_true_open_room_of_its_actual_metric_atlas B μ read p' U Uo U₀).ne'⟩
  have existsX(u:E₀):=c30rTod5_the_actual_first_order_stationary_drift_is_one_intrinsic_vector_in_every_angular_room_of_the_same_original_charged_horizon A u.val u.property
  choose X Xr using existsX
  exact ⟨⟨B,μ,μf,positive,fun i=>congrFun chart i,target,density,fw,bk,read,X,Xr⟩⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_charged_horizon_produces_its_full_support_angular_measure_and_every_actual_trial_current