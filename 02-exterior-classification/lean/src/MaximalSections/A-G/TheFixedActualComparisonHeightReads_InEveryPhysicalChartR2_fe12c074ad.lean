import C30RTod5TheActualFixedComparisonHeightHasOneContinuousPhysicalAngleR3
import TOD4_TOD5_GRAPH_ACTUAL_THE_ORIGINAL_STATIONARY_DIAGONAL_IS_AN_EXACT_NORMALIZED_ZERO_ON_THE_SAME_FILLED_PHYSICAL_ATLAS_R4
import C30RTod5OneNativeSharpFamily

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

/-- At a later parameter the one fixed comparison height need not
be a positive graph on the WHOLE doubled filling. Its pressure,
where known positive on a retained region, is nevertheless
exactly the inverse norm of its own clock on every chart of the
entire physical stationary tube over that region. This reads the
same conormal under each actual transition, without registering
an unrelated positive graph at the comparison parameter. -/
theorem c30rTod5_the_fixed_comparison_clocks_actual_pressure_is_the_same_centered_native_pressure_at_every_height_and_every_chart
    {B : Type*} [TopologicalSpace B] (A : ActualSpatialMetricAtlas B)
    (D : ActualFillingNativeADMAtlas A) (s : ℝ) (w : B→ℝ)
    (C : ∀ p,ContDiffOn ℝ 2 (w∘(A.chart p).symm) (A.chart p).target)
    (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) (c h : ℝ) :
    let x := (A.chart p).symm y
    let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c
    graphActualClockSquare (D.metricAt s p) θ (actualAxisRepack.symm (h,y))=
      actualFillingCenteredNativePressure A D s x (w∘(A.chart x).symm) := by
  intro x θ
  let r := actualFillingNativeADMRead (B:=B)
  let z := actualAxisRepack.symm (h,y)
  let y₀ := A.chart x x
  let J := actualSpatialJacobian (A.transition p x) y
  let P := actualFillingStationaryBlock J
  let K := actualFillingStationaryBlock J⁻¹
  let G := D.metricAt s x
  let H := D.metricAt s p
  let g := G (r x y₀)
  let h₀ := H (r p y)
  let b := actualFillingTimeGraphConormal (actualFillingNativeGraphSlope A w x (r x y₀))
  let a := actualFillingTimeGraphConormal (actualFillingNativeGraphSlope A w p (r p y))
  have X : x∈(A.chart p).source∩(A.chart x).source := ⟨(A.chart p).map_target Y,A.memSource x⟩
  have yread : A.chart p x=y := (A.chart p).right_inv Y
  have Y₀ : y₀∈(A.chart x).target := (A.chart x).map_source X.2
  have m : h₀=P.transpose*g*P := by
    have I := D.same_metric_overlap s p x x X
    rw [yread] at I
    exact I
  have jU : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    intro Z
    have n : h₀.det<0 := (actualFilling_native_ADM_metric_same_negative_and_symmetric D s p y Y).1
    rw [m,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
      show P.det=J.det from actualFilling_stationary_block_determinant J,Z] at n
    simp at n
  have gU : IsUnit g.det := isUnit_iff_ne_zero.mpr (actualFilling_native_ADM_metric_same_negative_and_symmetric D s x y₀ Y₀).1.ne
  have KK : P*K=1 := by
    change actualFillingStationaryBlock J*actualFillingStationaryBlock J⁻¹=1
    rw [actualFilling_stationary_block_product,Matrix.mul_nonsing_inv _ jU,actualFilling_stationary_block_one]
  have ha : a=P.transpose.mulVec b := by
    change actualFillingTimeGraphConormal (actualFillingNativeGraphSlope A w p (r p y))=_
    have R (q : B) (y : SpaceModel) (_ : y∈(A.chart q).target) :
        (actualAxisRepack (r q y)).2=y := by
      simp only [r,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
    have E := actualFilling_native_graph_slope_same_C2_chart_covector A w r R C p x x X
    rw [yread] at E
    rw [E]
    exact (actualFilling_stationary_block_conormal_pull_same J
      (actualFillingNativeGraphSlope A w x (r x y₀))).symm
  have iread : h₀⁻¹=K*g⁻¹*K.transpose := by
    rw [m]
    exact actualFilling_stationary_written_inverse_pull J g jU gU
  have zread : (actualAxisRepack z).2=y := by
    simp only [z,ContinuousLinearEquiv.apply_symm_apply]
  have met : H z=h₀ := by
    simp only [h₀,H,ActualFillingNativeADMAtlas.metricAt,zread,r,actualFillingNativeADMRead,
      ContinuousLinearEquiv.apply_symm_apply]
  have dw : DifferentiableAt ℝ (w∘(A.chart p).symm) (actualAxisRepack z).2 := by
    rw [zread]
    exact ((C p).contDiffAt ((A.chart p).open_target.mem_nhds Y)).differentiableAt (by simp)
  have col := c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height
    (w∘(A.chart p).symm) c z dw
  have col₀ : graphActualClockCovector θ z=a := by
    change graphActualClockCovector (c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c) z=_
    rw [col]
    congr 1
  have readClock : graphActualClockSquare H θ z= -(a ⬝ᵥ (h₀⁻¹*ᵥ a)) := by
    unfold graphActualClockSquare graphActualClockGradient
    rw [col₀,met]
    rfl
  have Q : -(a ⬝ᵥ (h₀⁻¹*ᵥ a))= -(b ⬝ᵥ (g⁻¹*ᵥ b)) := by
    rw [ha,iread]
    exact (actualFilling_stationary_norm_pressure_transport P K g⁻¹ b KK).2
  have sym := (actualFilling_native_ADM_metric_same_negative_and_symmetric D s x y₀ Y₀).2
  have Pc : actualFillingCenteredNativePressure A D s x (w∘(A.chart x).symm)=
      -(b ⬝ᵥ (g⁻¹*ᵥ b)) :=
    actualFilling_true_pressure_same_full_conormal_quadratic G (actualFillingNativeGraphSlope A w x) (r x y₀) sym
  exact readClock.trans (Q.trans Pc.symm)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_fixed_comparison_clocks_actual_pressure_is_the_same_centered_native_pressure_at_every_height_and_every_chart
