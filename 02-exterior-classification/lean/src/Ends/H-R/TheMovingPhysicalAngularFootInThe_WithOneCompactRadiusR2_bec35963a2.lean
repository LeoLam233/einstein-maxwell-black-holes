import C30RSeatEndsAllThreeGenuinePositiveGravityRimsHaveAnActualAngularAndNormalScaledFirstJetOfTheUncutCanonicalMetricOnTheirOwnEntirePositiveRatioBoxesR3
namespace EMClassification.C30RSeatEnds
open Set Function Filter Metric Matrix ClassificationInput Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Mat" => (Matrix Ix4 Ix4 ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S] {H:ClassificationInput (M:=M) (S:=S)}
/-- The cap is read at the moving genuine angular label, not held constant across
the ratio chart; the same spatial and temporal derivative columns act on both tensors. -/
def actualMeasuredRindlerCapInItsMovingAngularRatio (cap:ℝ→Ω→Mat)(ψ:E→E)(c:Ω)(ε s:ℝ)(z:E):Mat:=
 let P:=normalizedRindlerShapeJacobian ψ z
 P.transpose*cap s (c+ε • (axisRead 2 z,axisRead 3 z))*P

theorem the_same_open_axis_values_on_the_actual_receiving_angle_transfer_the_uniform_full_metric_jet_of_the_true_rindler_writer_to_its_moving_physical_cap_on_one_compact_ratio_window
    (X:E→M)(Q:ActualNormalizedErnstPotentials H)(g:ℝ→Cov2)(O K Z:Set E)(μ ν κ:ℝ)
    (price:ActualPositiveRatioPriceOfTheOriginalRindlerWriter X Q g O K Z μ ν κ)
    (zc:IsCompact Z)(G L:Set Ω)(go:IsOpen G)(lc:IsCompact L)(lg:L⊆G)
    (foot:∀c∈L,c30rTod5LiftArmScreen c∈K)(cap:ℝ→Ω→Mat)
    (onAxis:∀s∈Icc (0:ℝ) 1,∀y∈G,g s (c30rTod5LiftArmScreen y)=cap s y):
    let ψ:=actualTwoRatioRindlerShape μ ν κ
    ∃d>0,∃B≥0,∀s∈Icc (0:ℝ) 1,∀c∈L,∀ε∈Ioo (0:ℝ) d,∀z∈Z,
      c+ε • (axisRead 2 z,axisRead 3 z)∈G ∧
      c30rTod5LiftArmScreen c+ε • ψ z∈O ∧
      0<(c30rTod5LiftArmScreen c+ε • ψ z) 0 ∧ 0<(c30rTod5LiftArmScreen c+ε • ψ z) 1 ∧
      ‖actualPhysicalFullMetricJet (actualRindlerShrunkFourTensor X Q s ε (c30rTod5LiftArmScreen c) ψ) z-
       actualPhysicalFullMetricJet (actualMeasuredRindlerCapInItsMovingAngularRatio cap ψ c ε s) z‖≤B*ε:=by
  intro ψ
  obtain ⟨b,bp,B,Bp,est⟩:=price
  let π: E→Ω:=fun z=>(axisRead 2 z,axisRead 3 z)
  have pc:Continuous π:=(axisRead 2).continuous.prodMk (axisRead 3).continuous
  obtain ⟨m,mm⟩:=zc.exists_bound_of_continuousOn pc.continuousOn
  obtain ⟨r,rp,inside⟩:=lc.exists_cthickening_subset_open go lg
  let T:=max 0 m+1
  have tp:0<T:=by dsimp only [T];positivity
  refine ⟨min b (r/T),lt_min bp (div_pos rp tp),B,Bp,?_⟩
  intro s hs c hc ε he z hz
  let move:=fun w:E=>c+ε • π w
  have mc:Continuous move:=by
    change Continuous ((fun _ : E=>c)+(fun _ : E=>ε) • π)
    exact continuous_const.add ((continuous_const : Continuous (fun _ : E=>ε)).smul pc)
  have close:move z∈G:=by
    apply inside
    apply mem_cthickening_of_dist_le _ c _ L hc
    have a:= (lt_div_iff₀ tp).mp (he.2.trans_le (min_le_right _ _))
    have bb:‖π z‖≤T:=(mm z hz).trans ((le_max_right 0 m).trans (le_add_of_nonneg_right zero_le_one))
    have d0:‖ε • π z‖≤r:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos he.1];exact (mul_le_mul_of_nonneg_left bb he.1.le).trans a.le
    simpa [move,dist_eq_norm] using d0
  obtain ⟨live,pa,pb,old⟩:=est s hs _ (foot c hc) ε ⟨he.1,he.2.trans_le (min_le_left _ _)⟩ z hz
  refine ⟨close,live,pa,pb,?_⟩
  let F:=fun w:E=>originalRindlerPhysicalAngularZoom g ψ actualRindlerAngularIncrement (ε,(s,c30rTod5LiftArmScreen c),w)
  let S:=actualMeasuredRindlerCapInItsMovingAngularRatio cap ψ c ε s
  have germ:F=ᶠ[𝓝 z]S:=by
    filter_upwards [mc.continuousAt.preimage_mem_nhds (go.mem_nhds close)] with w hw
    have eq:c30rTod5LiftArmScreen c+ε • actualRindlerAngularIncrement w=c30rTod5LiftArmScreen (move w):=by
      apply PiLp.ext;intro i;fin_cases i <;> simp [move,π,c30rTod5LiftArmScreen,actualRindlerAngularIncrement,eAxis]
    change (normalizedRindlerShapeJacobian ψ w).transpose*g s _*_= (normalizedRindlerShapeJacobian ψ w).transpose*cap s (move w)*_
    rw [eq,onAxis s hs _ hw]
  have J:actualPhysicalFullMetricJet F z=actualPhysicalFullMetricJet S z:=
    Prod.ext germ.self_of_nhds (funext fun i=>congrArg (fun A:E→L[ℝ]Mat=>A (eAxis i)) germ.fderiv_eq)
  change ‖_-actualPhysicalFullMetricJet S z‖≤_
  rw [←J]
  exact old
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_open_axis_values_on_the_actual_receiving_angle_transfer_the_uniform_full_metric_jet_of_the_true_rindler_writer_to_its_moving_physical_cap_on_one_compact_ratio_window
