import TOD4_CARTAN_TWO_R3
import GEODESIC_ACTUAL_NORMAL_ENERGY
import STATIONARY_WRITTEN_CHART_CORE_R3

/-! Real stationary pullback in the original ambient chart, including
both tangent slots. The original flow is not changed or regauged. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Manifold Topology
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

def chartWrittenFlow (φ : StationaryFlow M) (p : M)
    (a : ℝ × SpaceTimeModel) : SpaceTimeModel :=
  let e := extChartAt STModel p
  e (φ.eval a.1 (e.symm a.2))

theorem actualWrittenTensor_pullback
    (φ : StationaryFlow M) (F : MetricField M) (hF : StationaryTensor φ F)
    (p : M) (t : ℝ) (x u v : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target)
    (ht : φ.eval t ((extChartAt STModel p).symm x) ∈ (extChartAt STModel p).source) :
    let q := chartWrittenFlow φ p (t,x)
    let J := fderiv ℝ (fun y : SpaceTimeModel => chartWrittenFlow φ p (t,y)) x
    chartB (coordTensor F p) q (J u) (J v) = chartB (coordTensor F p) x u v := by
  let e := extChartAt STModel p
  let y := e.symm x
  let s := φ.eval t y
  let q := e s
  let W := fun z : SpaceTimeModel => e (φ.eval t (e.symm z))
  let J := fderiv ℝ W x
  let D := mfderiv STModel STModel (φ.eval t) y
  let E := mfderiv STModel STModel e.symm x
  change chartB (coordTensor F p) q (J u) (J v) = chartB (coordTensor F p) x u v
  have hφ : MDifferentiableAt STModel STModel (φ.eval t) y :=
    (hF t).1.contMDiffAt.mdifferentiableAt (by simp)
  have hts : φ.eval t y ∈ (chartAt SpaceTimeModel p).source := by
    simpa only [y,e,extChartAt_source] using ht
  have hJ (w : SpaceTimeModel) :
      J w = mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e s (D (E w)) := by
    have hh := writtenChart_actual_chain (φ.eval t) p p x w hx hφ hts
    change (mfderiv 𝓘(ℝ,SpaceTimeModel) 𝓘(ℝ,SpaceTimeModel) W x w : SpaceTimeModel) =
      mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e s (D (E w)) at hh
    rwa [mfderiv_eq_fderiv] at hh
  have hphys (w : SpaceTimeModel) :
      mfderiv STModel STModel e.symm q (J w) = D (E w) := by
    rw [hJ w]
    exact physicalTangent_chart_right_inverse_at_source p s ht (D (E w))
  have hq : e.symm q = s := e.left_inv ht
  rw [chartB_physical, chartB_physical]
  change F (e.symm q) (mfderiv STModel STModel e.symm q (J u))
      (mfderiv STModel STModel e.symm q (J v)) = F y (E u) (E v)
  rw [hphys u, hphys v, hq]
  exact ((hF t).2 y (E u) (E v)).symm

theorem chartPhysicalContraction_axes
    (T : (x : M) → TVec x) (F : MetricField M)
    (p : M) (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target)
    (i : Ix4) :
    let e := extChartAt STModel p
    let V : SpaceTimeModel → SpaceTimeModel := fun y => mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (e.symm y) (T (e.symm y))
    contractTwo (fun y a => V y a) (coordTensor F p) x i =
      F (e.symm x) (T (e.symm x)) (mfderiv STModel STModel e.symm x (eAxis i)) := by
  let e := extChartAt STModel p
  let V : SpaceTimeModel → SpaceTimeModel := fun y => mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (e.symm y) (T (e.symm y))
  change contractTwo (fun y a => V y a) (coordTensor F p) x i =
    F (e.symm x) (T (e.symm x)) (mfderiv STModel STModel e.symm x (eAxis i))
  have hD : mfderiv STModel STModel e.symm x (V x) = T (e.symm x) :=
    physicalTangent_chart_right_inverse p x hx (T (e.symm x))
  calc
    _ = chartB (coordTensor F p) x (V x) (eAxis i) := by
      rw [chartB_eval]
      have h (a b : Ix4) : eAxis a b = if b = a then 1 else 0 := rfl
      simp [h, mul_ite, contractTwo, mul_comm]
    _ = _ := by rw [chartB_physical, hD]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualWrittenTensor_pullback
#print axioms EMClassification.Tod4.chartPhysicalContraction_axes
