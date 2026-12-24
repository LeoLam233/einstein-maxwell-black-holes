
import C30RSeatHorizontalGraphGaugeJets
import integration_tod3.StationaryActualCovectorPull

/- The covector is the actual lowered Killing column, not a similarly named
one-form with a prescribed exterior. In a nonlinear chart its one-jet has
a Hessian term; antisymmetrization cancels precisely that term. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter Function StationaryRicci StationaryTransform Tod4 Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem c30rActualExteriorOfReadOne
    (f : SpaceTimeModel → SpaceTimeModel) (w : SpaceTimeModel → V4)
    (x : SpaceTimeModel) (hf : ContDiffAt ℝ 2 f x)
    (hw : ∀ a, DifferentiableAt ℝ (fun z => w z a) (f x)) :
    writtenZetaExterior (c30rReadOne f w) x =
      actualCoordinatePull f (writtenZetaExterior w) x := by
  let a : WrittenCovector := fun y=>c30rGaugeOne (w y)
  have ad : DifferentiableAt ℝ a (f x) := by
    unfold a c30rGaugeOne
    exact DifferentiableAt.fun_sum (fun i _=>(hw i).smul (differentiableAt_const _))
  have wa : (fun y i=>a y (eAxis i))=w := by
    funext y i
    exact c30rGaugeOne_axis _ i
  ext i j
  have h := actual_exterior_covector_chart_pull a f x hf ad i j
  rw [wa] at h
  exact h

theorem c30rActualLowerClockGermOfStationaryPull
    (f : SpaceTimeModel → SpaceTimeModel) (g G : Cov2) (x : SpaceTimeModel)
    (hf : ContDiffAt ℝ 2 f x)
    (time : ∀ (y : SpaceTimeModel) (t : ℝ), f (y+t • eAxis 0) = f y+t • eAxis 0)
    (eqg : G =ᶠ[𝓝 x] actualCoordinatePull f g) :
    writtenStationaryY G =ᶠ[𝓝 x] c30rReadOne f (writtenStationaryY g) := by
  have phys : (fun y=>c30rGaugeOne (writtenStationaryY g y)) =
      fun y=>chartB g y (eAxis 0) := by
    funext y
    apply ContinuousLinearMap.ext
    intro u
    rw [← sum_smul_eAxis u]
    simp only [map_sum,map_smul,c30rGaugeOne_axis,chartB_axes,
      writtenStationaryY,writtenMatrix,stationaryLowerTime]
  have diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono (fun _ h => h.differentiableAt (by norm_num))
  filter_upwards [diff, eqg] with y dy eqy
  funext i
  have rowEq : writtenStationaryY G y i = writtenStationaryY (actualCoordinatePull f g) y i := by
    simp only [writtenStationaryY,writtenMatrix,stationaryLowerTime,eqy]
  rw [rowEq,actual_pull_time_lower g f (fun _=>eAxis 0) y dy
    (c30rTimeAffineClockColumn f time y dy) i]
  change sectionPullOne f (fun z=>chartB g z (eAxis 0)) y (eAxis i) =
    sectionPullOne f (fun z=>c30rGaugeOne (writtenStationaryY g z)) y (eAxis i)
  rw [phys]

/-- The exact exterior of the original Killing flat in a true time-affine
chart change. An equality of metric values at only the base point would
not justify this conclusion. -/
theorem c30rActualKillingExteriorOfStationaryPull
    (f : SpaceTimeModel → SpaceTimeModel) (g G : Cov2) (x : SpaceTimeModel)
    (hf : ContDiffAt ℝ 2 f x)
    (hg : ∀ a b, DifferentiableAt ℝ (fun z => g z a b) (f x))
    (time : ∀ (y : SpaceTimeModel) (t : ℝ), f (y+t • eAxis 0) = f y+t • eAxis 0)
    (eqg : G =ᶠ[𝓝 x] actualCoordinatePull f g) :
    writtenZetaExterior (writtenStationaryY G) x =
      actualCoordinatePull f (writtenZetaExterior (writtenStationaryY g)) x := by
  have Y := c30rActualLowerClockGermOfStationaryPull f g G x hf time eqg
  have d (i j : Ix4) :
      chartOnePartial (writtenStationaryY G) x i j =
        chartOnePartial (c30rReadOne f (writtenStationaryY g)) x i j := by
    have jEq : (fun u=>writtenStationaryY G u j) =ᶠ[𝓝 x]
        (fun u=>c30rReadOne f (writtenStationaryY g) u j) :=
      Y.mono (fun _ h=>congrFun h j)
    exact DFunLike.congr_fun jEq.fderiv_eq (eAxis i)
  calc
    _ = writtenZetaExterior (c30rReadOne f (writtenStationaryY g)) x := by
      ext i j
      change chartOnePartial (writtenStationaryY G) x i j -
        chartOnePartial (writtenStationaryY G) x j i = _
      rw [d i j, d j i]
      rfl
    _ = _ := c30rActualExteriorOfReadOne f (writtenStationaryY g) x hf (fun a => hg 0 a)

#print axioms c30rActualExteriorOfReadOne
#print axioms c30rActualKillingExteriorOfStationaryPull
end
end EMClassification.Tod3.ChartCovariance
