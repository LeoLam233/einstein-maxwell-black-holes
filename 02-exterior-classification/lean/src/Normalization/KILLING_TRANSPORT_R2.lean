import TOD2_NORM_KILLING_COMM_R4
import Mathlib.Tactic.Linarith

/-! The genuine Killing second covariant derivative is controlled by
the ambient curvature times the same T. This consumes the local
Killing identity from the written stationary isometry, not a new
bounded second derivative assumption on T. -/
namespace EMClassification
open Set Function Filter
open scoped ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 3100000
local notation "E" => SpaceTimeModel

theorem norm_actual_killing_hessian_skew {G : Cov2} {V : E→E} {x : E}
    (h : MetricConnectionAt G x) (reg : ContDiffAt ℝ (1+1) V x)
    (kill : normKillingNear G V x) (U A B : E) :
    chartB G x (normChartNablaTwo G V x U A) B+
      chartB G x A (normChartNablaTwo G V x U B)=0 := by
  let Y (A y : E) := normChartNabla G V y A
  let l := normChartLine x U
  have hl : HasDerivAt l U 0 := normChartLine_jet x U
  have l0 : l 0=x := by simp [l,normChartLine]
  have jY (A : E) : HasDerivAt (Y A∘l) (fderiv ℝ (Y A) x U) 0 :=
    norm_chart_line_differentiates (Y A) U (norm_chart_nabla_regular h reg A)
  have jA := h.pair_deriv hl l0 (jY A) (hasDerivAt_const (0:ℝ) B)
  have jB := h.pair_deriv hl l0 (hasDerivAt_const (0:ℝ) A) (jY B)
  simp only [comp_apply,l0,zero_add] at jA jB
  let S (A : E) := fderiv ℝ (Y A) x U+chartGamma G x U (Y A x)
  let J (t : ℝ) := chartB G (l t) (Y A (l t)) B+
    chartB G (l t) A (Y B (l t))
  have D : HasDerivAt J (chartB G x (S A) B +
      chartB G x (Y A x) (chartGamma G x U B)+
      (chartB G x (chartGamma G x U A) (Y B x)+chartB G x A (S B))) 0 := jA.add jB
  have kn : ∀ᶠ y in 𝓝 (l 0),∀ a b,
      chartB G y (Y a y) b+chartB G y a (Y b y)=0 := by
    rw [l0]
    exact kill
  have E0 : J=ᶠ[𝓝 0] fun _=>0 := by
    filter_upwards [hl.continuousAt.eventually kn] with t ht
    exact ht A B
  have zer : HasDerivAt J 0 0 := (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq E0
  have C₀ := D.unique zer
  have C₁ := kill.self_of_nhds (chartGamma G x U A) B
  have C₂ := kill.self_of_nhds A (chartGamma G x U B)
  change chartB G x (Y (chartGamma G x U A) x) B+
    chartB G x (chartGamma G x U A) (Y B x)=0 at C₁
  change chartB G x (Y A x) (chartGamma G x U B)+
    chartB G x A (Y (chartGamma G x U B) x)=0 at C₂
  change chartB G x (S A-Y (chartGamma G x U A) x) B+
    chartB G x A (S B-Y (chartGamma G x U B) x)=0
  simp only [map_sub,sub_apply]
  linarith only [C₀,C₁,C₂]

theorem norm_actual_killing_transport {G : Cov2} {V : E→E} {x : E}
    (h : MetricConnectionAt G x) (reg : ContDiffAt ℝ (1+1) V x)
    (kill : normKillingNear G V x) (A B C : E) :
    2*chartB G x (normChartNablaTwo G V x A B) C =
      chartB G x (normChartCurvature G x A B (V x)) C-
      chartB G x (normChartCurvature G x B C (V x)) A+
      chartB G x (normChartCurvature G x C A (V x)) B := by
  let K (A B C : E) := chartB G x (normChartNablaTwo G V x A B) C
  let R (A B C : E) := chartB G x (normChartCurvature G x A B (V x)) C
  have skew (A B C : E) : K A B C + K A C B=0 := by
    have H := norm_actual_killing_hessian_skew h reg kill A B C
    rw [h.symm B] at H
    exact H
  have comm (A B C : E) : K A B C-K B A C=R A B C := by
    have H := congrArg (fun z=>chartB G x z C) (norm_actual_ricci_commutator h reg A B)
    simpa only [map_sub,sub_apply] using H
  change 2*K A B C=R A B C-R B C A+R C A B
  linarith only [skew A B C,skew B C A,skew C A B,comm A B C,comm B C A,comm C A B]

end
end EMClassification
#print axioms EMClassification.norm_actual_killing_hessian_skew
#print axioms EMClassification.norm_actual_killing_transport
