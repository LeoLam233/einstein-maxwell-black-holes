import GEODESIC_PATH_NEMYTSKII_C2_R4

open Set
open scoped ContDiff
namespace EMClassification.GeodesicPath

universe u v
variable {K : Type v} [TopologicalSpace K] [CompactSpace K]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- The true path-space substitution retains every finite derivative. The
range space is quantified inside the induction because the next actual
derivative is a phase map with values in continuous operators. -/
theorem pathPostcompose_contDiff_nat (n : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : E → F) (hf : ContDiff ℝ n f),
      ContDiff ℝ n (pathPostcompose f hf.continuous : C(K,E) → C(K,F)) := by
  induction n with
  | zero =>
    intro F _ _ f hf
    apply contDiff_zero.mpr
    apply continuous_iff_continuousAt.mpr
    intro u
    apply Metric.continuousAt_iff.mpr
    intro e he
    have hUC := (isCompact_closedBall (0 : E) (‖u‖+1)).uniformContinuousOn_of_continuous
      hf.continuous.continuousOn
    obtain ⟨d,hd,h⟩ := Metric.uniformContinuousOn_iff.mp hUC (e/2) (half_pos he)
    refine ⟨min d 1, lt_min hd zero_lt_one, ?_⟩
    intro v hv
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (half_lt_self he)
    apply (ContinuousMap.norm_le _ (half_pos he).le).mpr
    intro t
    have hdu : ‖v t-u t‖ < min d 1 :=
      (ContinuousMap.norm_coe_le_norm (v-u) t).trans_lt
        (by simpa only [dist_eq_norm] using hv)
    have hut : u t ∈ Metric.closedBall (0 : E) (‖u‖+1) :=
      Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]
        exact (u.norm_coe_le_norm t).trans (le_add_of_nonneg_right zero_le_one))
    have hvt : v t ∈ Metric.closedBall (0 : E) (‖u‖+1) :=
      Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]
        calc
          ‖v t‖ = ‖(v t-u t) + u t‖ := by rw [sub_add_cancel]
          _ ≤ ‖v t-u t‖ + ‖u t‖ := norm_add_le _ _
          _ ≤ ‖u‖+1 := by
            have hle : ‖v t-u t‖ ≤ 1 := hdu.le.trans (min_le_right _ _)
            linarith [u.norm_coe_le_norm t])
    change ‖f (v t)-f (u t)‖ ≤ e/2
    have hh := h _ hvt _ hut (by
      rw [dist_eq_norm]
      exact hdu.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at hh
    exact hh.le
  | succ n ih =>
    intro F _ _ f hf
    have Hs : ContDiff ℝ ((n : WithTop ℕ∞) + 1) f := by simpa only [Nat.cast_succ] using hf
    obtain ⟨hd,_,hdf⟩ := contDiff_succ_iff_fderiv.mp Hs
    have H (u : C(K,E)) := pathPostcompose_hasFDerivAt_of_continuousDerivative
      f hf.continuous hd hdf.continuous u
    have Hout : ContDiff ℝ ((n : WithTop ℕ∞) + 1)
        (pathPostcompose f hf.continuous : C(K,E) → C(K,F)) := by
      refine contDiff_succ_iff_fderiv.mpr ⟨fun u => (H u).differentiableAt, by simp, ?_⟩
      have hEq : fderiv ℝ (pathPostcompose f hf.continuous : C(K,E) → C(K,F)) =
          fun u : C(K,E) => pointwiseActionL (pathPostcompose (fderiv ℝ f) hdf.continuous u) :=
        funext fun u => (H u).fderiv
      rw [hEq]
      let P : C(K,E →L[ℝ] F) →L[ℝ] (C(K,E) →L[ℝ] C(K,F)) := pointwiseActionL
      have hP : ContDiff ℝ n P := ContinuousLinearMap.contDiff _
      have hpost : ContDiff ℝ n (pathPostcompose (fderiv ℝ f) hdf.continuous :
          C(K,E) → C(K,E →L[ℝ] F)) := ih _ hdf
      exact hP.comp hpost
    simpa only [Nat.cast_succ] using Hout

theorem pathPostcompose_contDiff_all {F : Type u}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (pathPostcompose f hf.continuous : C(K,E) → C(K,F)) :=
  contDiff_infty.mpr fun n => pathPostcompose_contDiff_nat n f (contDiff_infty.mp hf n)

end EMClassification.GeodesicPath
#print axioms EMClassification.GeodesicPath.pathPostcompose_contDiff_nat
#print axioms EMClassification.GeodesicPath.pathPostcompose_contDiff_all
