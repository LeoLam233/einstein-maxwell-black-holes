import C30RTod5TheActualClosedFillingMaximalGraphIsUniqueUpToItsOwnAdditiveHeightR5
import C30RTod5TheTwoIdenticalActualOuterAnnularTestFluxesAreNonpositiveWhileTheirStaticRemainderKeepsItsOwnMeasureR2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C1_RESIDUAL_SAME_CONTINUOUS_FIELD_R2

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {X:Type*}[TopologicalSpace X][ChartedSpace SpaceModel X]
  [IsManifold CutModel ∞ X][T2Space X][MeasurableSpace X][BorelSpace X]
  [Nonempty X][SecondCountableTopology X][CompactSpace X][PreconnectedSpace X]

set_option maxHeartbeats 0 in
/-- All padded smooth weak tests of the actual stationary graph flux
are obtained from the same closed original maximal equation. A
localized height may equal the graph only on its true end: wherever
it does not, the padded test multiplier is actually zero. The scalar
being tested is the original graph's true self-pairing throughout. -/
theorem c30rTod5_the_actual_maximal_graph_on_its_closed_filling_owns_its_padded_end_tests_and_the_same_continuous_flux_in_every_original_chart
    (A:ActualSpatialMetricAtlas X)[IsFiniteMeasure A.volume]
    (D:ActualFillingNativeADMAtlas A)(s:ℝ)(u v:X→ℝ)
    (U:ContMDiff CutModel RModel ∞ u)(V:ContMDiff CutModel RModel ∞ v)
    (he:∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (P:D.pressureAdmissible s u)(Z:actualFillingCompactADMPhysicalResidual A D s u=0)
    (B:ℝ)(agree:∀x,|v x|≤B ∨ v=ᶠ[𝓝 x] u):
    let R:=D.registerSameHeight s u
      (fun p=>(contMDiffOn_iff_contDiffOn.mp (U.comp_contMDiffOn (he p))).of_le (by simp)) P
    let flux (x:X):=∑ i:Ix3,
      chartDirectional (endUnitAxis i) (u∘(A.chart x).symm) (A.chart x x)*
        R.current.field x (A.chart x x) i
    Continuous flux ∧ Integrable flux A.volume ∧
      (∀ p x,x∈(A.chart p).source→
        let y:=(A.chart p) x
        let z:=actualFillingNativeADMRead p y
        let G:=D.metricAt s p
        let a:=actualFillingNativeGraphSlope A u p
        flux x=(∑ i:Ix3,chartDirectional (endUnitAxis i) (u∘(A.chart p).symm) y*
          stationaryGraphSpatialFlux G a z i)/actualHorizontalChartDensity (A.metric p) y) ∧
      ∀ ε>0,(∫ x,actualOuterSmoothTruncationMultiplier B ε (v x)*flux x ∂A.volume)=0:=by
  intro R flux
  have zero:R.residual=0:=
    (c30rLead14_registered_maximal_residual_is_the_same_real_compact_ADM_residual A D R s u rfl rfl rfl).trans Z
  have cut (g:X→ℝ)(G:ContMDiff CutModel RModel ∞ g)(x:X):
      (R.current.cutoff he g G).samePhysicalDiv x=∑ i:Ix3,
        chartDirectional (endUnitAxis i) (g∘(A.chart x).symm) (A.chart x x)*
          R.current.field x (A.chart x x) i:=by
    let a:=A.chart x x
    have src:a∈(A.chart x).target:=(A.chart x).map_source (A.memSource x)
    have de:R.current.writtenDiv x a=0:=congrFun zero x
    change (R.current.cutoff he g G).writtenDiv x a=_
    rw [R.current.cutoff_same_written_product he g G x a src,de]
    rw [mul_zero,zero_add]
  have self:(R.current.cutoff he u U).samePhysicalDiv=flux:=funext (cut u U)
  have I:Integrable flux A.volume:=self ▸ (actualFilling_physical_C1_current_same_fixed_mean_zero
    A (R.current.cutoff he u U) he).1
  have F:Continuous flux:=self ▸ (R.current.cutoff he u U).samePhysicalDiv_continuous
  refine ⟨F,I,?_,?_⟩
  · intro p x X y z G a
    let J:=R.current.cutoff he u U
    have yy:y∈(A.chart p).target:=(A.chart p).map_source X
    have z₁:R.current.writtenDiv p y=0:=
      (R.current.same_written_div_on_overlap x p x ⟨A.memSource x,X⟩).symm.trans (congrFun zero x)
    rw [←self]
    change J.writtenDiv x (A.chart x x)=_
    rw [J.same_written_div_on_overlap x p x ⟨A.memSource x,X⟩,
      R.current.cutoff_same_written_product he u U p y yy,z₁,mul_zero,zero_add]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    change chartDirectional (endUnitAxis i) (u∘(A.chart p).symm) y*
      (stationaryGraphSpatialFlux G a z i/actualHorizontalChartDensity (A.metric p) y)=_
    exact (mul_div_assoc _ _ _).symm
  intro ε ep
  let g:=actualOuterSmoothTruncationTest B ε
  let h:=g∘v
  obtain ⟨gC,gD⟩:=actualOuter_same_smooth_truncation_test_derivative B ε
  have gS:ContMDiff RModel RModel ∞ g := contMDiff_iff_contDiff.mpr gC
  have hC:ContMDiff CutModel RModel ∞ h:=gS.comp V
  have clk(x:X)(i:Ix3):
      chartDirectional (endUnitAxis i) (h∘(A.chart x).symm) (A.chart x x)=
        actualOuterSmoothTruncationMultiplier B ε (v x) *
          chartDirectional (endUnitAxis i) (u∘(A.chart x).symm) (A.chart x x):=by
    let e:=A.chart x
    let y:=e x
    have Y:y∈e.target:=e.map_source (A.memSource x)
    have read:e.symm y=x:=e.left_inv (A.memSource x)
    have Vc:ContDiffOn ℝ ∞ (v∘e.symm) e.target:=contMDiffOn_iff_contDiffOn.mp (V.comp_contMDiffOn (he x))
    have vd:DifferentiableAt ℝ (v∘e.symm) y:=
      (Vc.contDiffAt (e.open_target.mem_nhds Y)).differentiableAt (by simp)
    have gg:HasDerivAt g (actualOuterSmoothTruncationMultiplier B ε (v x)) ((v∘e.symm) y):=by
      rw [Function.comp_apply,read]
      exact gD (v x)
    have hh:=gg.hasFDerivAt.comp y vd.hasFDerivAt
    change fderiv ℝ (g∘(v∘e.symm)) y (endUnitAxis i)=_
    rw [hh.fderiv,ContinuousLinearMap.comp_apply]
    change (fderiv ℝ (v∘e.symm) y (endUnitAxis i)) • actualOuterSmoothTruncationMultiplier B ε (v x)=_
    rw [smul_eq_mul,mul_comm]
    rcases agree x with bound|same
    · rw [actualOuter_same_smooth_truncation_multiplier_zero_of_bounded_height B ε (v x) ep bound,zero_mul,zero_mul]
    · have C:ContinuousAt e.symm y:=e.continuousAt_symm Y
      have C':Tendsto e.symm (𝓝 y) (𝓝 x):=by simpa only [ContinuousAt,read] using C
      have eq:(v∘e.symm)=ᶠ[𝓝 y] (u∘e.symm):=C'.eventually same
      rw [eq.fderiv_eq]
      rfl
  have equation(x:X):
      (R.current.cutoff he h hC).samePhysicalDiv x=
        actualOuterSmoothTruncationMultiplier B ε (v x)*flux x:=by
    rw [cut h hC x]
    unfold flux
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [clk x i,mul_assoc]
  exact (funext equation) ▸
    (actualFilling_physical_C1_current_same_fixed_mean_zero A (R.current.cutoff he h hC) he).2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_maximal_graph_on_its_closed_filling_owns_its_padded_end_tests_and_the_same_continuous_flux_in_every_original_chart
