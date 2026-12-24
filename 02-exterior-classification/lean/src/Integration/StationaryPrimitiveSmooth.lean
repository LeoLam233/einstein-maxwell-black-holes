import integration_tod3.StationaryPrimitivePoincare
import integration_tod3.StationaryPrimitiveSmoothIntegral

/-! Smoothness of the very same radial primitive used to solve
dW=Θ. No unrelated smoother primitive is substituted when taking
the angle/spacetime jets of the transformed Einstein equations. -/
namespace EMClassification.Tod3.StationaryPrimitive
open Set
open scoped ContDiff Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem thetaKernel_joint_regular_order (n : ℕ∞ω) (B : E→TwoCLM E) (o : E) (U : Set E)
    (hB : ContDiffOn ℝ n B U) :
    ContDiffOn ℝ n (fun p : E×ℝ=>thetaKernel B o p.1 p.2) (thetaKernelDom o U) := by
  have hR : ContDiff ℝ n (fun p : E×ℝ=>thetaRay o p.1 p.2) :=
    contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))
  have hC : ContDiffOn ℝ n (fun p : E×ℝ=>B (thetaRay o p.1 p.2)) (thetaKernelDom o U) :=
    hB.comp hR.contDiffOn (fun _ h=>h)
  have hX : ContDiff ℝ n (fun p : E×ℝ=>p.1-o) := contDiff_fst.sub contDiff_const
  exact contDiff_snd.contDiffOn.smul (hC.clm_apply hX.contDiffOn)

theorem actualRadialOne_regular_order (n : ℕ) (B : E→TwoCLM E) (o : E) (U : Set E)
    (hU : IsOpen U) (hC : Convex ℝ U) (ho : o∈U) (hB : ContDiffOn ℝ ((n:ℕ∞ω)+1) B U) :
    ContDiffOn ℝ (n:ℕ∞ω) (actualRadialOne B o) U := by
  have hStrip : U×ˢ Icc (0:ℝ) 1 ⊆ thetaKernelDom o U :=
    fun p hp=>thetaRay_convex U hC o p.1 ho hp.1 p.2 hp.2
  exact actual_interval_integral_contDiffOn n (fun p=>thetaKernel B o p.1 p.2) U (thetaKernelDom o U)
    hU (thetaKernel_joint_open o U hU) hStrip (thetaKernel_joint_regular_order _ B o U hB)

theorem actualRadialOne_smooth (B : E→TwoCLM E) (o : E) (U : Set E)
    (hU : IsOpen U) (hC : Convex ℝ U) (ho : o∈U) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (actualRadialOne B o) U := by
  apply contDiffOn_infty.mpr
  intro n
  exact actualRadialOne_regular_order n B o U hU hC ho
    (hB.of_le (by simp))

#print axioms actualRadialOne_regular_order
#print axioms actualRadialOne_smooth
end
end EMClassification.Tod3.StationaryPrimitive

