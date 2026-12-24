import C30RTod5TheActualFixedComparisonHeightHasOneContinuousPhysicalAngleR3
import C30RTod5ARealLocalObserverPaysTheExactFiniteMaximalGraphInTheUnchangedSharpMetricR2
import C30RTod5TheRetainedPhysicalWeightUsesItsActualMaximalNormalCharts

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B]

/-- The scalar comparison angle of the registered height reads at its
actual event and at every translated height of that event. The same
fixed defining function and the same moving unit normal enter both
sides. A positive inverse slot for the unshifted coordinate is not
required. -/
theorem c30rTod5_the_same_registered_sharp_angle_and_clock_read_at_every_true_stationary_height
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (u u₀ : B→ℝ)
    (C : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (C₀ : ∀ p,ContDiffOn ℝ 2 (u₀∘(A.chart p).symm) (A.chart p).target)
    (P : D.pressureAdmissible s u)
    (sym : ∀ p y,y∈(A.chart p).target→
      (D.metricAt s p (actualFillingNativeADMRead p y)).transpose=
        D.metricAt s p (actualFillingNativeADMRead p y)) :
    let R := D.registerSameHeight s u C P
    let Q := fun p=>R.writtenFixedComparisonPressure u₀ p (A.chart p p)
    let v := fun p=>R.writtenFixedComparisonAngle u₀ p (A.chart p p)
    Continuous Q ∧ (∀ x,0<Q x→ContinuousAt v x) ∧
      ∀ p y,y∈(A.chart p).target→∀ c t : ℝ,
        let G := D.metricAt s p
        let w := u∘(A.chart p).symm
        let z := actualAxisRepack.symm (t,y)
        let σ := c30rTod5TrueComparisonClock (u₀∘(A.chart p).symm) c
        Q ((A.chart p).symm y)=graphActualClockSquare G σ z ∧
        v ((A.chart p).symm y)= -chartB G z
          (stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope w) z)
          (graphActualTemporalObserver G σ z) := by
  intro R Q v
  obtain ⟨Qc,vc,read⟩ :=
    R.the_same_fixed_height_owns_one_continuous_physical_angle_on_the_retained_piece u₀
      (fun p y _=>by
        change (actualAxisRepack (actualFillingNativeADMRead p y)).2=y
        rw [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]) C₀ sym
  refine ⟨Qc,vc,?_⟩
  intro p y Y c t G w z σ
  let z₀ := R.read p y
  let f := u₀∘(A.chart p).symm
  have yz : (actualAxisRepack z).2=y := by
    simp only [z,ContinuousLinearEquiv.apply_symm_apply]
  have yz₀ : (actualAxisRepack z₀).2=y := by
    change (actualAxisRepack (actualFillingNativeADMRead p y)).2=y
    rw [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
  have M : G z=G z₀ := by
    simp only [G,ActualFillingNativeADMAtlas.metricAt,yz,yz₀]
  have a : actualGraphVerticalPhysicalSlope w z=R.slope p z₀ := by
    funext i
    change (actualGraphFullJetDisplay w (actualAxisRepack z).2).2.2 i=
      fderiv ℝ w (actualAxisRepack z₀).2 (endUnitAxis i)
    rw [actualGraph_same_regraph_actual_slope_in_Appendix_axis,yz,yz₀]
  have F : DifferentiableAt ℝ f y :=
    ((C₀ p).contDiffAt ((A.chart p).open_target.mem_nhds Y)).differentiableAt (by norm_num)
  have bz : DifferentiableAt ℝ f (actualAxisRepack z).2 := yz.symm ▸ F
  have bz₀ : DifferentiableAt ℝ f (actualAxisRepack z₀).2 := yz₀.symm ▸ F
  have b : graphActualClockCovector σ z=graphActualClockCovector σ z₀ := by
    change graphActualClockCovector (c30rTod5TrueComparisonClock f c) z=
      graphActualClockCovector (c30rTod5TrueComparisonClock f c) z₀
    rw [c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height f c z bz,
      c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height f c z₀ bz₀,yz,yz₀]
  have q : graphActualClockSquare G σ z=graphActualClockSquare G σ z₀ := by
    simp only [graphActualClockSquare,graphActualClockGradient,M,b]
  have o : graphActualTemporalObserver G σ z=graphActualTemporalObserver G σ z₀ := by
    simp only [graphActualTemporalObserver,q,graphActualClockGradient,M,b]
  have n : stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope w) z=
      stationaryGraphNormalCoord G (R.slope p) z₀ := by
    simp only [stationaryGraphNormalCoord,stationaryGraphPressure,M,a]
  obtain ⟨hp,hv⟩ := read p y Y c
  change Q ((A.chart p).symm y)=graphActualClockSquare G σ z₀ at hp
  change v ((A.chart p).symm y)= -chartB G z₀ (stationaryGraphNormalCoord G (R.slope p) z₀)
    (graphActualTemporalObserver G σ z₀) at hv
  exact ⟨hp.trans q.symm,hv.trans (by simp only [chartB_eval,M,n,o])⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_registered_sharp_angle_and_clock_read_at_every_true_stationary_height
