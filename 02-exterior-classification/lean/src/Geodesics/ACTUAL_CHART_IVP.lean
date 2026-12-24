import GEODESIC_ACTUAL_WRITTEN_SPRAY_CUTOFF_SOLVE_R2
import GEODESIC_ACTUAL_FIXED_BOX_STAYS_IN_CORE
import GEODESIC_ACTUAL_AFFINE_TIME_SCALE

open Set Filter
open scoped Topology ContDiff Manifold
namespace EMClassification
open GeodesicPath
noncomputable section

/-- A local solution constructed in the chosen chart. Its extension by
an integral is used only to read off derivatives at the two endpoints. -/
structure ActualChartIVP (G : Cov2) (O : Set SpaceTimeModel) (z : SpaceTimeModel) where
  T : ℝ
  pos : 0 < T
  U : Set GeodesicState
  isOpen : IsOpen U
  mem : (z,0) ∈ U
  f : GeodesicState → GeodesicState
  smooth : ContDiff ℝ (1+1) f
  germ : f =ᶠ[𝓝 ((z,0) : GeodesicState)] geodesicField G
  sol : GeodesicState → C(TimeBox T,GeodesicState)
  rest : sol (z,0) = ContinuousMap.const _ (z,0)
  regular : ∀ x ∈ U, ContDiffAt ℝ (1+1) sol x
  integral : ∀ x ∈ U, sol x = ContinuousMap.const _ x +
    pathPrimitiveCLM T pos.le (pathPostcompose f smooth.continuous (sol x))
  chart : ∀ x ∈ U, ∀ t : TimeBox T, (sol x t).1 ∈ O
  uncut : ∀ x ∈ U, ∀ t : TimeBox T, f (sol x t) = geodesicField G (sol x t)

theorem actualChartIVP_exists
    {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel 1 M]
    (g : MetricField M) (hg : SmoothTwoTensor g) (hL : LorentzSignature g)
    (p : M) (O : Set SpaceTimeModel) (ho : IsOpen O)
    (hsub : O ⊆ (extChartAt STModel p).target) (z : SpaceTimeModel) (hz : z ∈ O) :
    Nonempty (ActualChartIVP (coordTensor g p) O z) := by
  let P : GeodesicState := (z,0)
  let D := (Prod.fst : GeodesicState → SpaceTimeModel) ⁻¹' O
  have hD : IsOpen D := ho.preimage continuous_fst
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hD.mem_nhds (show P ∈ D from hz))
  let b : ContDiffBump P := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hb : Metric.closedBall P b.rOut ⊆
      (Prod.fst : GeodesicState → SpaceTimeModel) ⁻¹' (extChartAt STModel p).target :=
    fun _ hx => hsub (hball hx)
  obtain ⟨f,hf,hcore,T,hT,U,hU,hPU,sol,hsol,hreg,heq⟩ :=
    actualWrittenGeodesicField_cutoff_localSolve g hg hL p z b hb
  obtain ⟨W,hW,hWo,hPW⟩ := mem_nhds_iff.mp (hreg.eventually (by decide))
  obtain ⟨V,hV,hPV,hVU,hstay⟩ := actualFixedBox_stays_in_core P b.rIn b.rIn_pos
    sol hsol hreg.continuousAt (U ∩ W) (hU.inter hWo) ⟨hPU,hPW⟩
  have hgerm : f =ᶠ[𝓝 P] geodesicField (coordTensor g p) := by
    filter_upwards [Metric.closedBall_mem_nhds P b.rIn_pos] with x hx
    exact hcore x hx
  refine ⟨⟨T,hT,V,hV,hPV,f,hf,hgerm,sol,hsol,
    fun _ hx => hW (hVU hx).2,fun x hx => heq x (hVU hx).1,?_,?_⟩⟩
  · intro x hx t
    exact hball (Metric.closedBall_subset_closedBall b.rIn_lt_rOut.le (hstay x hx t))
  · intro x hx t
    exact hcore _ (hstay x hx t)

namespace ActualChartIVP
variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel} (A : ActualChartIVP G O z)

def arc (x : GeodesicState) (t : ℝ) : GeodesicState :=
  x + ∫ s in (0:ℝ)..t, clampPath A.T A.pos.le
    (pathPostcompose A.f A.smooth.continuous (A.sol x)) s

theorem arc_zero (x : GeodesicState) : A.arc x 0 = x := by
  simp [arc]

theorem arc_eq_sol {x : GeodesicState} (hx : x ∈ A.U) (t : TimeBox A.T) :
    A.arc x t.val = A.sol x t := by
  exact (congrArg (fun u : C(TimeBox A.T,GeodesicState) => u t) (A.integral x hx)).symm

/-- The entire closed-time family solves the actual, not the cutoff, geodesic equation. -/
theorem arc_true {x : GeodesicState} (hx : x ∈ A.U) :
    TrueGeodesicArc G O (A.arc x) (Icc (-A.T) A.T) := by
  intro t ht
  let s : TimeBox A.T := ⟨t,ht⟩
  have hval : A.arc x t = A.sol x s := A.arc_eq_sol hx s
  rw [hval,← A.uncut x hx s]
  refine ⟨A.chart x hx s,?_⟩
  let v := pathPostcompose A.f A.smooth.continuous (A.sol x)
  have hv : clampPath A.T A.pos.le v t = A.f (A.sol x s) := by
    change v (clampTime A.T A.pos.le s.val) = _
    rw [clampTime_eq_of_mem]
    rfl
  rw [←hv]
  exact (pathPrimitive_hasDerivAt A.T A.pos.le v t).const_add x

theorem arc_contDiffAt {x : GeodesicState} (hx : x ∈ A.U) (t : TimeBox A.T) :
    ContDiffAt ℝ (1+1) (fun y => A.arc y t.val) x := by
  have he : (fun y => A.arc y t.val) =ᶠ[𝓝 x] evaluatePathCLM t ∘ A.sol := by
    filter_upwards [A.isOpen.mem_nhds hx] with y hy
    exact A.arc_eq_sol hy t
  exact ((evaluatePathCLM t).contDiff.contDiffAt.comp x (A.regular x hx)).congr_of_eventuallyEq he

end ActualChartIVP
end
end EMClassification
#print axioms EMClassification.actualChartIVP_exists
#print axioms EMClassification.ActualChartIVP.arc_zero
#print axioms EMClassification.ActualChartIVP.arc_eq_sol
#print axioms EMClassification.ActualChartIVP.arc_true
#print axioms EMClassification.ActualChartIVP.arc_contDiffAt
