import C30RTod5TheTrueWrittenAffineClockMeasuresItsExactInverseTimeEntryAndEveryActualComparisonMargin

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel

/-- The fixed actual regular finite writer has a strict time entry
at its own central face. On a single smaller real ball this supplies
the quantitative vertical and all diagonal prices used when recovering
regular old slopes from the same measured scaled graph. -/
theorem c30rTod5_the_same_true_regular_finite_metric_at_its_own_face_pays_uniform_vertical_and_diagonal_prices_on_one_actual_open_ball
    (G:Cov2)(U:Set E)(Uo:IsOpen U)(z₀:E)(zU:z₀∈U)
    (gs:∀i:Ix4,ContinuousOn (fun z=>G z i i) U)(tim:G z₀ 0 0<0):
    ∃r>0,∃b>0,∃A≥0,ball z₀ r⊆U ∧
      ∀z∈ball z₀ r,b^2≤ -G z 0 0 ∧ ∀i:Ix4,|G z i i|≤A:=by
  classical
  let m:=-(G z₀ 0 0)/2
  have mp:0<m:=half_pos (neg_pos.mpr tim)
  let A:=1+∑i:Ix4,|G z₀ i i|
  have A0:0≤A:=by dsimp only [A];positivity
  have c(i:Ix4):ContinuousAt (fun z=>G z i i) z₀:=(gs i).continuousAt (Uo.mem_nhds zU)
  have e₁:∀ᶠ z in 𝓝 z₀,dist (G z 0 0) (G z₀ 0 0)<m:=
    (c 0).eventually (ball_mem_nhds _ mp)
  have ei(i:Ix4):∀ᶠ z in 𝓝 z₀,dist (G z i i) (G z₀ i i)<1:=
    (c i).eventually (ball_mem_nhds _ zero_lt_one)
  have e₂:∀ᶠ z in 𝓝 z₀,∀i:Ix4,dist (G z i i) (G z₀ i i)<1:=Filter.eventually_all.mpr ei
  have all:∀ᶠ z in 𝓝 z₀,z∈U ∧ dist (G z 0 0) (G z₀ 0 0)<m ∧
      ∀i:Ix4,dist (G z i i) (G z₀ i i)<1:=
    (Uo.eventually_mem zU).and (e₁.and e₂)
  obtain ⟨r,rp,paid⟩:=Metric.mem_nhds_iff.mp all
  refine ⟨r,rp,Real.sqrt m,Real.sqrt_pos.mpr mp,A,A0,fun z hz=>(paid hz).1,?_⟩
  intro z hz
  have price:=paid hz
  refine ⟨?_,?_⟩
  · rw [Real.sq_sqrt mp.le]
    have f:|G z 0 0-G z₀ 0 0|<m:=by simpa only [Real.dist_eq] using price.2.1
    have r: G z 0 0-G z₀ 0 0<m:=lt_of_le_of_lt (le_abs_self _) f
    dsimp only [m] at r ⊢
    linarith only [r]
  · intro i
    have f:|G z i i-G z₀ i i|<1:=by simpa only [Real.dist_eq] using price.2.2 i
    have g:|G z₀ i i|≤∑j:Ix4,|G z₀ j j|:=
      Finset.single_le_sum (fun j _=>abs_nonneg (G z₀ j j)) (Finset.mem_univ i)
    calc
      |G z i i|≤|G z i i-G z₀ i i|+|G z₀ i i|:=by
        simpa only [sub_add_cancel] using abs_add_le (G z i i-G z₀ i i) (G z₀ i i)
      _≤A:=add_le_add f.le g

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_regular_finite_metric_at_its_own_face_pays_uniform_vertical_and_diagonal_prices_on_one_actual_open_ball
