import GEODESIC_PATH_NEMYTSKII_UNIFORM_TAYLOR
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

open Set
namespace EMClassification.GeodesicPath

variable {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The path superposition derivative on one actual finite-dimensional
phase ball. The uniform Taylor estimate comes from the true fderiv on
one compact larger ball and the ordinary convex mean-value theorem. -/
theorem pathPostcompose_hasFDerivAt_on_innerBall
    (φ : E → F) (hφ : Continuous φ) (u : C(K,E)) (c : E)
    {r R : ℝ} (hr : r < R)
    (hu : ∀ t, u t ∈ Metric.closedBall c r)
    (hd : ∀ z ∈ Metric.closedBall c R, DifferentiableAt ℝ φ z)
    (hf : ContinuousOn (fderiv ℝ φ) (Metric.closedBall c R)) :
    ∃ dφ : C(K,E →L[ℝ] F), (∀ t, dφ t = fderiv ℝ φ (u t)) ∧
      HasFDerivAt (pathPostcompose φ hφ) (pointwiseAction dφ) u := by
  have huR (t : K) : u t ∈ Metric.closedBall c R :=
    Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp (hu t)).trans hr.le)
  let dφ : C(K,E →L[ℝ] F) :=
    ⟨fun t => fderiv ℝ φ (u t),hf.comp_continuous u.continuous huR⟩
  refine ⟨dφ,fun _ => rfl,?_⟩
  apply pathPostcompose_hasFDerivAt_of_uniformTaylor
  intro ε hε
  have hUC := (isCompact_closedBall c R).uniformContinuousOn_of_continuous hf
  obtain ⟨δ,hδ,hosc⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
  let d := min δ (R-r)
  have hdpos : 0 < d := lt_min hδ (sub_pos.mpr hr)
  refine ⟨d,hdpos,?_⟩
  intro t v hv
  let B := Metric.ball (u t) d
  have hB : B ⊆ Metric.closedBall c R := by
    intro z hz
    have hzx := Metric.mem_ball.mp hz
    have hrad := Metric.mem_closedBall.mp (hu t)
    apply Metric.mem_closedBall.mpr
    calc
      dist z c ≤ dist z (u t) + dist (u t) c := dist_triangle _ _ _
      _ ≤ (R-r)+r := add_le_add (hzx.le.trans (min_le_right _ _)) hrad
      _ = R := sub_add_cancel R r
  have hosc' (z : E) (hz : z ∈ B) :
      ‖fderiv ℝ φ z-fderiv ℝ φ (u t)‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (hosc z (hB hz) (u t) (huR t)
      ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _))).le
  have hx : u t ∈ B := Metric.mem_ball_self hdpos
  have hy : u t+v ∈ B := by
    apply Metric.mem_ball.mpr
    simpa only [dist_eq_norm,add_sub_cancel_left] using hv
  have h := (convex_ball (u t) d).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => hd z (hB hz)) hosc' hx hy
  simpa only [add_sub_cancel_left,dφ,ContinuousMap.coe_mk] using h

end EMClassification.GeodesicPath

#print axioms EMClassification.GeodesicPath.pathPostcompose_hasFDerivAt_on_innerBall
