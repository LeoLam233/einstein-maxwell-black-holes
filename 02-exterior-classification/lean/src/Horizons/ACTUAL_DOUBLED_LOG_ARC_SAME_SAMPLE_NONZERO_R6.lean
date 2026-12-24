import TOD6_HORIZON_ACTUAL_RECOVERED_INTERIOR_ARC_VELOCITY_TIP

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

set_option maxHeartbeats 850000 in
/-- At affine time one-half the doubled true logarithm launch
reaches the original point and has nonzero velocity whenever
the physical terminal logarithm tangent is nonzero. -/
theorem ActualNormalBox.actual_doubled_log_arc_same_sample_nonzero
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    {A : ActualChartIVP G O z} (B : ActualNormalBox A)
    (hG : RegularSpray G O) {x y : SpaceTimeModel}
    (hx : x ∈ ball z B.r) (hy : y ∈ ball z B.r)
    (hNon : B.tip x y ≠ 0) :
    let v := B.log x y
    let I := A.unitArc (x,(2:ℝ) • v)
    (I ((1:ℝ)/2)).1 = y ∧ (I ((1:ℝ)/2)).2 ≠ 0 := by
  dsimp only
  let v := B.log x y
  let I := A.unitArc (x,(2:ℝ) • v)
  have hSmall : ‖(2:ℝ) • v‖ < B.δ := by
    have hV := B.velocity_small hx hy
    change ‖v‖ < B.δ/2 at hV
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith only [hV]
  have hSc : ((1:ℝ)/2) • ((2:ℝ) • v) = v := by
    rw [smul_smul,show ((1:ℝ)/2)*2 = 1 by norm_num,one_smul]
  have hRaw : A.exp (x,((1:ℝ)/2) • ((2:ℝ) • v)) = (I ((1:ℝ)/2)).1 :=
    B.radial_path hG hx hSmall ((1:ℝ)/2) (by norm_num)
  have hEnd : A.exp (x,v) = y := B.log_right hx hy
  have hFix : (I ((1:ℝ)/2)).1 = y :=
    hRaw.symm.trans ((congrArg (fun u => A.exp (x,u)) hSc).trans hEnd)
  refine ⟨hFix,?_⟩
  have hTip : B.tip x y = ((1:ℝ)/2) • (I ((1:ℝ)/2)).2 :=
    B.actual_recovered_interior_arc_velocity_reads_same_log_tip hG hx hy v 1 (by norm_num)
      hSmall (by simp only [one_smul,v])
  intro hn
  exact hNon (hTip.trans ((congrArg (fun w : SpaceTimeModel => ((1:ℝ)/2) • w) hn).trans (smul_zero _)))

end
end EMClassification
#print axioms EMClassification.ActualNormalBox.actual_doubled_log_arc_same_sample_nonzero

