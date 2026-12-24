import MODEL_FOUNDATION_R3

/-! C30R L2960: the oriented dual of the original Maxwell field is closed
in every actual exterior chart.  At field zeros the orientation is read
from the real transition Jacobians, not reconstructed from F. -/
namespace EMClassification.Tod4
open Set Filter
open scoped Manifold Topology
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem orientationSign_germ {D : Set M} (hD : IsOpen D)
    (o : ActualOrientationOn D) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target)
    (hDx : (extChartAt STModel p).symm x ∈ D) :
    (o.sign p) =ᶠ[𝓝 x] fun _ => o.sign p x := by
  let e := extChartAt STModel p
  let U := e.target ∩ e.symm ⁻¹' D
  have hu : IsOpen U :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) hD
  have hxu : x ∈ U := ⟨hx, hDx⟩
  have hc : ContinuousAt (o.sign p) x :=
    (o.continuous p).continuousAt (hu.mem_nhds hxu)
  filter_upwards [hu.mem_nhds hxu,
    hc.eventually (Metric.ball_mem_nhds (o.sign p x) (show (0 : ℝ) < 1 by norm_num))] with y hy hb
  have hy' := o.sign_unit p y hy.1 hy.2
  have hx' := o.sign_unit p x hx hDx
  rw [Real.dist_eq] at hb
  rcases hy' with h | h <;> rcases hx' with k | k
  · exact h.trans k.symm
  · exfalso; norm_num [h, k] at hb
  · exfalso; norm_num [h, k] at hb
  · exact h.trans k.symm

theorem actualDual_closed {D : Set M} (hD : IsOpen D)
    (g F G : MetricField M) (heq : PhysicalEquations g F)
    (hstar : ActualDualOn D g F G)
    (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target)
    (hDx : (extChartAt STModel p).symm x ∈ D)
    (i j k : Ix4) :
    exteriorDerivative (coordTensor G p) x i j k = 0 := by
  obtain ⟨o, hG⟩ := hstar
  let e := extChartAt STModel p
  let U := e.target ∩ e.symm ⁻¹' D
  let H := hodgeTwo (coordTensor g p) (coordTensor F p)
  have hu : IsOpen U :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) hD
  have he (a b : Ix4) :
      (fun y => coordTensor G p y a b) =ᶠ[𝓝 x] fun y => o.sign p x * H y a b := by
    filter_upwards [hu.mem_nhds (show x ∈ U from ⟨hx, hDx⟩),
      orientationSign_germ hD o p x hx hDx] with y hy hs
    change o.sign p y = o.sign p x at hs
    rw [hG p y hy.1 hy.2 a b, hs]
  have hcl : exteriorDerivative H x i j k = 0 := (heq p x hx).2.2 i j k
  have hp (a b c : Ix4) :
      chartPartial (fun y => coordTensor G p y a b) x c =
        chartPartial (fun y => o.sign p x * H y a b) x c := by
    exact congrArg (fun J : SpaceTimeModel →L[ℝ] ℝ => J (eAxis c)) (he a b).fderiv_eq
  unfold exteriorDerivative at hcl ⊢
  rw [hp j k i, hp k i j, hp i j k]
  rcases o.sign_unit p x hx hDx with h | h
  · simpa only [h, one_mul] using hcl
  · simp only [h, neg_mul, one_mul, chartPartial, fderiv_fun_neg,
      neg_apply] at hcl ⊢
    linarith

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.orientationSign_germ
#print axioms EMClassification.Tod4.actualDual_closed
