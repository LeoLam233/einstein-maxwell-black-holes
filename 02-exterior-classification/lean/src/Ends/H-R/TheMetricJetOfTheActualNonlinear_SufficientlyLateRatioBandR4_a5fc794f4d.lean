import C30RSeatEndsTheSamePhysicalGraphSlopeAddsNoErrorToTheBarrierJetOfTheInstalledNonlinearEndSwitchOrItsOwnCanonicalModelInAnyActualRatioCoordinatesR3
import C30RTod5TheRealDegenerateRatioBandRetainsBothPhysicalBarrierCurvatureSignsFromItsActualFirstJetErrorR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Tod4
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
/-- The radius at which the original metric-jet estimate starts can be
arbitrarily small. The power is alpha=1-p on an extreme end or alpha=p
on a positive-gravity end; both actual margins dominate the same O(e)
first-jet error. All families here refer to the SAME comparison graphs. -/
theorem a_genuine_uniform_metric_jet_price_of_the_actual_inner_switch_preserves_pressure_and_both_quantitative_power_barrier_curvatures_on_its_own_true_late_radius_window
    {I:Type*}(K:Set C30RTod5BarrierFirstJet)(kc:IsCompact K)(ko:K⊆c30rTod5BarrierFirstJetDomain)
    (G M:Bool→ℝ→Cov2)(q:Bool→ℝ→GraphSlopeField)(x:Bool→ℝ→I→E)(U:Bool→ℝ→Set E)
    (α c D δ:ℝ)(a₀:0<α)(a₁:α<1)(cp:0<c)(dp:0≤D)(δp:0<δ)
    (room:∀b e,e∈Ioo (0:ℝ) δ→IsOpen (U b e))
    (location:∀b e i,e∈Ioo (0:ℝ) δ→x b e i∈U b e)
    (sG:∀b e,e∈Ioo (0:ℝ) δ→∀i j,ContDiffOn ℝ ∞ (fun z=>G b e z i j) (U b e))
    (sM:∀b e i,e∈Ioo (0:ℝ) δ→DifferentiableAt ℝ (M b e) (x b e i))
    (sq:∀b e,e∈Ioo (0:ℝ) δ→∀j,ContDiffOn ℝ ∞ (fun z=>q b e z j) (U b e))
    (sym:∀b e i,e∈Ioo (0:ℝ) δ→(G b e (x b e i)).transpose=G b e (x b e i))
    (old:∀b e i,e∈Ioo (0:ℝ) δ→c30rTod5NativeBarrierFirstJetOf (M b e) (q b e) (x b e i)∈K)
    (price:∀b e i,e∈Ioo (0:ℝ) δ→‖actualPhysicalFullMetricJet (G b e) (x b e i)-actualPhysicalFullMetricJet (M b e) (x b e i)‖≤D*e)
    (minus:∀e i,e∈Ioo (0:ℝ) δ→c30rTod5NativeBarrierMeanFromFirstJet (c30rTod5NativeBarrierFirstJetOf (M false e) (q false e) (x false e i)) ≤ -c*e^α)
    (plus:∀e i,e∈Ioo (0:ℝ) δ→c*e^α≤c30rTod5NativeBarrierMeanFromFirstJet (c30rTod5NativeBarrierFirstJetOf (M true e) (q true e) (x true e i))):
    ∃η>0,∀e∈Ioo (0:ℝ) η,∀i,
      (∀b,(G b e (x b e i)).det<0 ∧ 0<stationaryGraphPressure (G b e) (q b e) (x b e i)) ∧
      chartVectorDivergence (G false e) (stationaryGraphNormalCoord (G false e) (q false e)) (x false e i)≤ -(c/2)*e^α ∧
      (c/2)*e^α≤chartVectorDivergence (G true e) (stationaryGraphNormalCoord (G true e) (q true e)) (x true e i):=by
  let d:=δ/2
  have pos:0<d:=half_pos δp
  have eb(e:ℝ)(h:e∈Ioc (0:ℝ) 1):d*e∈Ioo (0:ℝ) δ:=
    ⟨mul_pos pos h.1,(mul_le_of_le_one_right pos.le h.2).trans_lt (half_lt_self δp)⟩
  have expid:1-(1-α)=α:=by ring
  let B:=c*d^α
  have bp:0<B:=mul_pos cp (Real.rpow_pos_of_pos pos _)
  have scale(e:ℝ)(h:0<e):c*(d*e)^α=B*e^(1-(1-α)):=by
    rw [expid,Real.mul_rpow pos.le h.le];dsimp [B];ring
  obtain ⟨h,hp,good⟩:=c30rTod5_the_same_actual_scaled_degenerate_barrier_metric_keeps_positive_pressure_and_both_true_four_dimensional_curvature_signs K kc ko
    (fun b e=>G b (d*e)) (fun b e=>M b (d*e)) (fun b e=>q b (d*e))
    (fun b e=>x b (d*e)) (fun b e=>U b (d*e)) (1-α) B (D*d) (by linarith) (by linarith)
    bp (mul_nonneg dp pos.le) (fun b e he=>room b _ (eb e he)) (fun b e i he=>location b _ i (eb e he))
    (fun b e he=>sG b _ (eb e he)) (fun b e he=>sq b _ (eb e he)) (fun b e i he=>sym b _ i (eb e he))
    (fun b e i he=>by
      have eq:=eb e he
      let z:=x b (d*e) i
      have al:= (room b _ eq).mem_nhds (location b _ i eq)
      have gd:DifferentiableAt ℝ (G b (d*e)) z:=differentiableAt_pi.mpr (fun i=>differentiableAt_pi.mpr (fun j=>
        ((sG b _ eq i j).contDiffAt al).differentiableAt (by simp)))
      have qd:DifferentiableAt ℝ (q b (d*e)) z:=differentiableAt_pi.mpr (fun j=>
        ((sq b _ eq j).contDiffAt al).differentiableAt (by simp))
      refine ⟨old b _ i eq,?_⟩
      rw [mul_assoc]
      exact the_same_real_comparison_graph_retains_the_entire_first_jet_price_of_its_actual_nonlinear_end_switch_with_constant_one _ _ _ z _ gd (sM b _ i eq) qd (price b _ i eq))
    (fun e i he=>by
      have v:=minus (d*e) i (eb e he)
      rw [neg_mul,scale e he.1,←neg_mul] at v
      exact v)
    (fun e i he=>by
      have v:=plus (d*e) i (eb e he)
      rw [scale e he.1] at v
      exact v)
  refine ⟨d*h,mul_pos pos hp,?_⟩
  intro e he i
  let u:=e/d
  have up:0<u:=div_pos he.1 pos
  have uh:u<h:=(div_lt_iff₀ pos).mpr (by simpa [mul_comm] using he.2)
  have du:d*u=e:=by dsimp [u];field_simp
  have weight:B/2*u^(1-(1-α))=c/2*e^α:=by
    rw [←du,expid,Real.mul_rpow pos.le up.le];dsimp [B];ring
  have got:=good u ⟨up,uh⟩ i
  rw [du,neg_mul,weight,←neg_mul] at got
  exact got
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_genuine_uniform_metric_jet_price_of_the_actual_inner_switch_preserves_pressure_and_both_quantitative_power_barrier_curvatures_on_its_own_true_late_radius_window
