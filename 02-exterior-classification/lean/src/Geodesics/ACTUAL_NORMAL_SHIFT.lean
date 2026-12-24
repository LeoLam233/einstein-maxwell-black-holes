import GEODESIC_ACTUAL_NORMAL_RADIAL_R2
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
namespace ActualNormalBox
variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    {A : ActualChartIVP G O z} (B : ActualNormalBox A) {x : SpaceTimeModel}

def jointLog (a : GeodesicState) := B.log a.1 a.2

theorem log_vertical (hG : RegularSpray G O) (hx : x ∈ Metric.ball z B.r)
    {w : SpaceTimeModel} (hw : ‖w‖ < B.δ) :
    fderiv ℝ B.jointLog (x,x) (0,w) = w := by
  have hreg : HasFDerivAt B.jointLog (fderiv ℝ B.jointLog (x,x)) (x,x) :=
    ((B.log_regular hx hx).differentiableAt (by decide)).hasFDerivAt
  let c := fun s => (A.unitArc (x,w) s).1
  have h0 : c 0 = x := by simp [c,A.unitArc_zero]
  have hc : HasDerivAt c w 0 := by
    have h := (ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel).hasFDerivAt.comp_hasDerivAt
      0 (A.unitArc_true (B.src x hx w hw).2 0 (by norm_num)).2
    change HasDerivAt c (A.unitArc (x,w) 0).2 0 at h
    rw [A.unitArc_zero] at h
    exact h
  have h := hreg.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const (0:ℝ) x).prodMk hc)
    (by simp only [h0])
  have hd : HasDerivAt (fun s : ℝ => s • w) w 0 := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const w
  apply h.unique
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one] with s hs
  change B.log x ((A.unitArc (x,w) s).1) = s • w
  rw [← B.radial_path hG hx hw s (Ioo_subset_Icc_self hs)]
  apply B.log_left hx
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg w) (abs_le.mpr (Ioo_subset_Icc_self hs))).trans_lt hw

/-- Move the centre to the past in the actual chart while holding the
old centre fixed. The velocity selector points to the future to first order. -/
theorem shifted_log_deriv (hG : RegularSpray G O) (hx : x ∈ Metric.ball z B.r)
    {w : SpaceTimeModel} (hw : ‖w‖ < B.δ) :
    HasDerivAt (fun s : ℝ => B.log (x + s • (-w)) x) w 0 := by
  let D := fderiv ℝ B.jointLog (x,x)
  have hreg : HasFDerivAt B.jointLog D (x,x) :=
    ((B.log_regular hx hx).differentiableAt (by decide)).hasFDerivAt
  let p := fun s : ℝ => x + s • (-w)
  have hp : HasDerivAt p (-w) 0 := by
    simpa only [p,id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const (-w)).const_add x)
  have h0 : p 0 = x := by simp [p]
  have hdiag : D (-w,-w) = 0 := by
    apply (hreg.comp_hasDerivAt_of_eq 0 (hp.prodMk hp) (by simp only [h0])).unique
    apply (hasDerivAt_const (0:ℝ) (0:SpaceTimeModel)).congr_of_eventuallyEq
    have hs : Tendsto p (𝓝 0) (𝓝 x) := h0 ▸ hp.continuousAt
    filter_upwards [hs.eventually (Metric.isOpen_ball.eventually_mem hx)] with t ht
    exact B.log_zero hG ht
  have hD : D (-w,0) = w := by
    calc
      D (-w,0) = D ((-w,-w) + (0,w)) := by simp
      _ = w := by rw [map_add,hdiag,zero_add]; exact B.log_vertical hG hx hw
  have h := hreg.comp_hasDerivAt_of_eq 0 (hp.prodMk (hasDerivAt_const (0:ℝ) x))
    (by simp only [h0])
  rw [hD] at h
  exact h

theorem shifted_log_limit (hG : RegularSpray G O) (hx : x ∈ Metric.ball z B.r)
    {w : SpaceTimeModel} (hw : ‖w‖ < B.δ) :
    Tendsto (fun s : ℝ => s⁻¹ • B.log (x + s • (-w)) x) (𝓝[>] 0) (𝓝 w) := by
  have hd := (B.shifted_log_deriv hG hx hw).tendsto_slope_zero_right
  simpa only [zero_add,zero_smul,add_zero,B.log_zero hG hx,sub_zero] using hd

end ActualNormalBox
end
end EMClassification
#print axioms EMClassification.ActualNormalBox.log_vertical
#print axioms EMClassification.ActualNormalBox.shifted_log_deriv
#print axioms EMClassification.ActualNormalBox.shifted_log_limit
