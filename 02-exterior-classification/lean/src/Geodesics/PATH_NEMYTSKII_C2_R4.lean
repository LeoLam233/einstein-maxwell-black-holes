import GEODESIC_PATH_NEMYTSKII_PHASE_BALL
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel

open Set
namespace EMClassification.GeodesicPath

variable {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For a genuinely differentiable phase map with continuous derivative,
the true derivative on compact-time path space is the pointwise
operator of the exact derivative along that phase path. -/
theorem pathPostcompose_hasFDerivAt_of_continuousDerivative
    (f : E → F) (hc : Continuous f) (hd : Differentiable ℝ f)
    (hdf : Continuous (fderiv ℝ f)) (u : C(K,E)) :
    HasFDerivAt (pathPostcompose f hc)
      (pointwiseActionL (pathPostcompose (fderiv ℝ f) hdf u)) u := by
  have hu (t : K) : u t ∈ Metric.closedBall (0 : E) ‖u‖ := by
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    exact u.norm_coe_le_norm t
  obtain ⟨d,hdread,hD⟩ := pathPostcompose_hasFDerivAt_on_innerBall
    f hc u (0 : E) (lt_add_of_pos_right ‖u‖ zero_lt_one)
      hu (fun z _ => hd z) hdf.continuousOn
  have he : d = pathPostcompose (fderiv ℝ f) hdf u := ContinuousMap.ext hdread
  rw [he] at hD
  exact hD

theorem pathPostcompose_contDiff_one
    (f : E → F) (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (pathPostcompose f hf.continuous : C(K,E) → C(K,F)) := by
  obtain ⟨hd,hc⟩ := contDiff_one_iff_fderiv.mp hf
  have H (u : C(K,E)) := pathPostcompose_hasFDerivAt_of_continuousDerivative f hf.continuous hd hc u
  apply contDiff_one_iff_fderiv.mpr
  refine ⟨fun u => (H u).differentiableAt,?_⟩
  have hEq : fderiv ℝ (pathPostcompose f hf.continuous) =
      fun u : C(K,E) => pointwiseActionL (pathPostcompose (fderiv ℝ f) hc u) :=
    funext fun u => (H u).fderiv
  rw [hEq]
  have hpost : Continuous (pathPostcompose (fderiv ℝ f) hc : C(K,E) → C(K,E →L[ℝ] F)) := by
    have hu (u : C(K,E)) (e : ℝ) (he : 0 < e) :
        ∃ d > 0, ∀ t (v : E), ‖v‖ < d →
          ‖fderiv ℝ f (u t+v)-fderiv ℝ f (u t)‖ < e := by
      have hm (t : K) : u t ∈ Metric.closedBall (0 : E) ‖u‖ := by
        simpa only [Metric.mem_closedBall,dist_zero_right] using u.norm_coe_le_norm t
      have hUC := (isCompact_closedBall (0 : E) (‖u‖+1)).uniformContinuousOn_of_continuous hc.continuousOn
      obtain ⟨d,hd,hh⟩ := Metric.uniformContinuousOn_iff.mp hUC e he
      refine ⟨min d 1,lt_min hd zero_lt_one,fun t v hv => ?_⟩
      have ht : u t ∈ Metric.closedBall (0 : E) (‖u‖+1) :=
        Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp (hm t)).trans (le_add_of_nonneg_right zero_le_one))
      have hv' : u t+v ∈ Metric.closedBall (0 : E) (‖u‖+1) := by
        apply Metric.mem_closedBall.mpr
        rw [dist_zero_right]
        exact (norm_add_le _ _).trans (add_le_add (u.norm_coe_le_norm t)
          (hv.le.trans (min_le_right _ _)))
      rw [← dist_eq_norm]
      exact hh _ hv' _ ht (by
        rw [dist_eq_norm,add_sub_cancel_left]
        exact hv.trans_le (min_le_left _ _))
    apply continuous_iff_continuousAt.mpr
    intro u
    apply Metric.continuousAt_iff.mpr
    intro e he
    obtain ⟨d,hd,hh⟩ := hu u (e/2) (half_pos he)
    refine ⟨d,hd,?_⟩
    intro v huv
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (half_lt_self he)
    apply (ContinuousMap.norm_le _ (half_pos he).le).mpr
    intro t
    have h := hh t ((v-u) t) ((ContinuousMap.norm_coe_le_norm (v-u) t).trans_lt
      (by simpa only [dist_eq_norm] using huv))
    change ‖fderiv ℝ f (v t)-fderiv ℝ f (u t)‖ ≤ e/2
    change ‖fderiv ℝ f (u t+(v t-u t))-fderiv ℝ f (u t)‖ < e/2 at h
    have ht : u t+(v t-u t) = v t := by abel
    rw [ht] at h
    exact h.le
  exact pointwiseActionL.continuous.comp hpost

set_option backward.isDefEq.respectTransparency false in
/-- The true path-space superposition map is CÂ² when the original
phase map is CÂ². The second derivative is obtained by applying the
same genuine path-space argument to the actual first derivative. -/
theorem pathPostcompose_contDiff_two
    (f : E → F) (hf : ContDiff ℝ (1+1) f) :
    ContDiff ℝ (1+1) (pathPostcompose f hf.continuous : C(K,E) → C(K,F)) := by
  obtain ⟨hd,_,hdf⟩ := contDiff_succ_iff_fderiv.mp hf
  have H (u : C(K,E)) := pathPostcompose_hasFDerivAt_of_continuousDerivative
    f hf.continuous hd hdf.continuous u
  apply contDiff_succ_iff_fderiv.mpr
  refine ⟨fun u => (H u).differentiableAt,by simp,?_⟩
  have hEq : fderiv ℝ (pathPostcompose f hf.continuous) =
      fun u : C(K,E) => pointwiseActionL (pathPostcompose (fderiv ℝ f) hdf.continuous u) :=
    funext fun u => (H u).fderiv
  rw [hEq]
  let P : C(K,E →L[ℝ] F) →L[ℝ] (C(K,E) →L[ℝ] C(K,F)) := pointwiseActionL
  have hP : ContDiff ℝ 1 P := ContinuousLinearMap.contDiff (𝕜:=ℝ) (n:=1) (E:=C(K,E →L[ℝ] F)) (F:=(C(K,E) →L[ℝ] C(K,F))) P
  have hpost : ContDiff ℝ 1 (pathPostcompose (fderiv ℝ f) hdf.continuous :
      C(K,E) → C(K,E →L[ℝ] F)) := pathPostcompose_contDiff_one _ hdf
  exact hP.comp hpost

end EMClassification.GeodesicPath

#print axioms EMClassification.GeodesicPath.pathPostcompose_hasFDerivAt_of_continuousDerivative
#print axioms EMClassification.GeodesicPath.pathPostcompose_contDiff_one
#print axioms EMClassification.GeodesicPath.pathPostcompose_contDiff_two
