import C30RLead14UniformPhysicalHeightsR4
import C30RLead14ActualSmoothFillingOpens
import C30RLead14RealADMResidualReconstructionR2

namespace EMClassification.Tod4
open Set Filter Function
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
open EMClassification.Tod3.SpinWeak
noncomputable section

variable {B : Type*} [TopologicalSpace B]

/-- The returned real R11 patch is allowed to choose its own
subsequence, independently at each proper old chart. It retains the
actual moving old-base reads of the same original graphs. -/
structure C30RLead14PhysicalStationaryLimitGerm
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A) (s : ℝ)
    (u : ℕ→B→ᵇℝ) (p : B) (y : SpaceModel) where
  W : Set SpaceModel
  openW : IsOpen W
  center : y∈W
  height : SpaceModel→ℝ
  smooth : ContDiffOn ℝ ∞ height W
  readHeight : ∀ z∈W,∃ (i : ℕ→ℕ) (q : ℕ→B),
    Tendsto i atTop atTop ∧ Tendsto q atTop (𝓝 ((A.chart p).symm z)) ∧
      Tendsto (fun k=>u (i k) (q k)) atTop (𝓝 (height z))
  strict : ∀ z∈W,0<stationaryGraphPressure (D.metricAt s p)
    (actualGraphVerticalPhysicalSlope height) (actualFillingNativeADMRead p z)
  divZero : ∀ z∈W,
    (∑ j : Ix3,chartDirectional (endUnitAxis j)
      (actualGraphVerticalFrozenJetFlux (D.metricAt s p) j.succ∘actualGraphFullJetDisplay height) z)=0

/-- The local smooth solutions, with potentially different moving
subsequences, solve the same global filled equation. No global jet
subsequence is postulated, no global limit derivative is provided,
and the genuine height normalization is carried by the same graphs. -/
theorem c30rLead14_uniform_original_limit_patches_the_actual_returned_maximal_germs
    [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A) (s : ℝ)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (u : ℕ→B→ᵇℝ) (w : B→ᵇℝ) (U : Tendsto u atTop (𝓝 w))
    (x₀ : B) (u0 : ∀ n,u n x₀=0)
    (rooms : ∀ p y,y∈(A.chart p).target→
      Nonempty (C30RLead14PhysicalStationaryLimitGerm A D s u p y)) :
    C30RLead14SmoothActualFilledMaximalHeight A D x₀ s := by
  have ne (p y) (R : C30RLead14PhysicalStationaryLimitGerm A D s u p y)
      (z : SpaceModel) (Z : z∈R.W) : (w∘(A.chart p).symm) z=R.height z := by
    obtain ⟨i,q,I,Q,H⟩ := R.readHeight z Z
    exact c30rLead14_uniform_height_limit_reads_the_actual_moving_event u w U i I q ((A.chart p).symm z)
      Q (R.height z) H
  have ev (p y) (R : C30RLead14PhysicalStationaryLimitGerm A D s u p y)
      (z : SpaceModel) (Z : z∈R.W) : (w∘(A.chart p).symm)=ᶠ[𝓝 z] R.height :=
    (R.openW.eventually_mem Z).mono (ne p y R)
  have C (p : B) : ContDiffOn ℝ ∞ (w∘(A.chart p).symm) (A.chart p).target := by
    intro y Y
    obtain ⟨R⟩ := rooms p y Y
    exact (((R.smooth.contDiffAt (R.openW.mem_nhds R.center)).congr_of_eventuallyEq
      (ev p y R y R.center))).contDiffWithinAt
  have P : D.pressureAdmissible s w := by
    intro p y Y
    obtain ⟨R⟩ := rooms p y Y
    let x := actualFillingNativeADMRead p y
    let v := (w∘(A.chart p).symm)
    have eq : actualFillingNativeGraphSlope A w p x=actualGraphVerticalPhysicalSlope v x := by
      funext j
      exact (actualGraph_same_regraph_actual_slope_in_Appendix_axis v (actualAxisRepack x).2 j).symm
    have ea : actualGraphVerticalPhysicalSlope v x=actualGraphVerticalPhysicalSlope R.height x := by
      unfold actualGraphVerticalPhysicalSlope
      dsimp only [x,actualFillingNativeADMRead]
      rw [ContinuousLinearEquiv.apply_symm_apply,(ev p y R y R.center).fderiv_eq]
    change 0<stationaryGraphPressure (D.metricAt s p) (actualFillingNativeGraphSlope A w p) x
    unfold stationaryGraphPressure
    simp only [eq,ea]
    exact R.strict y R.center
  have Law (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      (∑ j : Ix3,chartDirectional (endUnitAxis j)
      (actualGraphVerticalFrozenJetFlux (D.metricAt s p) j.succ∘actualGraphFullJetDisplay (w∘(A.chart p).symm)) y)=0 := by
    obtain ⟨R⟩ := rooms p y Y
    have eJ : actualGraphFullJetDisplay (w∘(A.chart p).symm) =ᶠ[𝓝 y] actualGraphFullJetDisplay R.height :=
      (R.openW.eventually_mem R.center).mono (fun z Z=>by
        simp only [actualGraphFullJetDisplay,ne p y R z Z,(ev p y R z Z).fderiv_eq])
    rw [←R.divZero y R.center]
    apply Finset.sum_congr rfl
    intro i _
    let K := actualGraphVerticalFrozenJetFlux (D.metricAt s p) i.succ
    exact congrArg (fun F : SpaceModel→L[ℝ]ℝ=>F (endUnitAxis i))
      ((eJ.fun_comp K).fderiv_eq)
  refine ⟨w,?_,?_,P,c30rLead14_the_actual_local_stationary_jet_equations_pay_the_global_unprojected_residual
    A D s w (fun p=>(C p).of_le (by simp)) P Law⟩
  · intro x
    have this : ContMDiffOn 𝓘(ℝ,SpaceModel) RModel ∞ (w∘(A.chart x).symm) (A.chart x).target :=
      contMDiffOn_iff_contDiffOn.mpr (C x)
    have W := this.comp (hq x) (fun z Z=>(A.chart x).map_source Z)
    have E : ContMDiffOn CutModel RModel ∞ (w:B→ℝ) (A.chart x).source :=
      W.congr (fun z Z=>congrArg w ((A.chart x).left_inv Z).symm)
    exact E.contMDiffAt ((A.chart x).open_source.mem_nhds (A.memSource x))
  · have H : Tendsto (fun n=>u (id n) ((fun _=>x₀) n)) atTop (𝓝 (0:ℝ)) :=
      tendsto_const_nhds.congr' (Eventually.of_forall (fun n=>(u0 n).symm))
    exact c30rLead14_uniform_height_limit_reads_the_actual_moving_event u w U id tendsto_id
      (fun _=>x₀) x₀ tendsto_const_nhds 0 H

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_uniform_original_limit_patches_the_actual_returned_maximal_germs
