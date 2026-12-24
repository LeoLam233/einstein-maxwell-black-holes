import integration_tod3.StationaryActualAffineChartTensor
import integration_tod3.StationaryActualKillingMetric
import TOD4_SPATIAL_EXTERIOR_PULLBACK_R2

/-! Exterior derivative of the same physical one-form, in written
spacetime slots before and after the actual nonlinear pullback. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

abbrev WrittenCovector := SpaceTimeModel→SpaceTimeModel→L[ℝ] ℝ

theorem actual_exterior_covector_axes
    (a : WrittenCovector) (x : SpaceTimeModel) (h : DifferentiableAt ℝ a x) (i j : Ix4) :
    writtenZetaExterior (fun y l=>a y (eAxis l)) x i j=
      Tod4.sectionExteriorAt a x (eAxis i) (eAxis j) := by
  have J (i j : Ix4) : chartPartial (fun y=>a y (eAxis j)) x i=
      fderiv ℝ a x (eAxis i) (eAxis j) := by
    let L := ContinuousLinearMap.apply ℝ ℝ (eAxis j)
    have D := L.hasFDerivAt.comp x h.hasFDerivAt
    change (fderiv ℝ (L ∘ a) x) (eAxis i)=_
    rw [D.fderiv]
    rfl
  change chartPartial (fun y=>a y (eAxis j)) x i-
      chartPartial (fun y=>a y (eAxis i)) x j=_
  rw [J,J]
  rfl

theorem actual_exterior_covector_chartB
    (a : WrittenCovector) (x : SpaceTimeModel) (h : DifferentiableAt ℝ a x)
    (u v : SpaceTimeModel) :
    chartB (writtenZetaExterior (fun y l=>a y (eAxis l))) x u v=
      Tod4.sectionExteriorAt a x u v := by
  have E (i j : Ix4) :
      chartB (writtenZetaExterior (fun y l=>a y (eAxis l))) x (eAxis i) (eAxis j)=
        Tod4.sectionExteriorAt a x (eAxis i) (eAxis j) :=
    (chartB_axes _ _ _ _).trans (actual_exterior_covector_axes a x h i j)
  rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,E]

theorem actual_exterior_covector_chart_pull
    (a : WrittenCovector) (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (hf : ContDiffAt ℝ 2 f x) (ha : DifferentiableAt ℝ a (f x)) (i j : Ix4) :
    writtenZetaExterior (fun y l=>Tod4.sectionPullOne f a y (eAxis l)) x i j=
      actualCoordinatePull f (writtenZetaExterior (fun y l=>a y (eAxis l))) x i j := by
  have hF := hf.differentiableAt (by decide)
  have hDf := (hf.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  have hA : DifferentiableAt ℝ (Tod4.sectionPullOne f a) x := (ha.comp x hF).clm_comp hDf
  rw [actual_exterior_covector_axes (Tod4.sectionPullOne f a) x hA,
    actual_coordinatePull_chartB f _ _ hF,actual_exterior_covector_chartB a (f x) ha]
  exact Tod4.sectionExteriorOne_pull f a x (eAxis i) (eAxis j) hf ha

theorem actual_pull_time_lower
    (g : Cov2) (f : SpaceTimeModel→SpaceTimeModel)
    (T : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (hf : DifferentiableAt ℝ f x) (time : fderiv ℝ f x (eAxis 0)=T (f x)) (i : Ix4) :
    writtenStationaryY (actualCoordinatePull f g) x i=
      Tod4.sectionPullOne f (fun y=>chartB g y (T y)) x (eAxis i) := by
  have R := actual_coordinatePull_chartB f g x hf 0 i
  rw [time] at R
  exact R

#print axioms actual_exterior_covector_axes
#print axioms actual_exterior_covector_chart_pull
#print axioms actual_pull_time_lower
end
end EMClassification.Tod3.ChartCovariance

