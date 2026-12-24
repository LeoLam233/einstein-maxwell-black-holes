import C30RTod5TheSameActualExtremeOriginalTimeAnglePaysOneTrueLipschitzSlopeAndPressureFloorForAllMeasuredFixedAlphaGraphJetsR2

namespace EMClassification.Tod4
open Set Function Matrix ContinuousLinearMap Metric Filter
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

/-- A physical receiving room has a compact convex reserve around
the true zero height event, before taking any old scale. Every
sufficiently small true roof on the same spatial ball lies in that
reserve; no alteration of the four-dimensional chart is needed. -/
theorem c30rTod5_one_true_fixed_alpha_spacetime_room_contains_a_convex_buffer_for_whole_small_event_roofs_and_their_real_spatial_comparison_cubes
    (W:Set E)(Wo:IsOpen W)(U:Set V)(Uo:IsOpen U)(p:V)(pU:p∈U)
    (qW:actualAxisRepack.symm (0,p)∈W):
    ∃K:Set E,IsCompact K ∧ Convex ℝ K ∧ K⊆W ∧ ∃d>0,∃b>0,
      closedBall p d⊆U ∧
      (∀h:V→ℝ,∀x∈closedBall p d,|h x|≤b→actualGraphTiltedRepackImmersion h x∈K) ∧
      ∀y∈closedBall p (d/2),∀x:V,
        (∀i:Ix3,|x i-y i|≤d/8)→x∈closedBall p d:=by
  let L:=actualAxisRepack.symm.toContinuousLinearMap
  let q:=actualAxisRepack.symm (0,p)
  obtain ⟨r,rp,rW⟩:=Metric.isOpen_iff.mp Wo q qW
  obtain ⟨a,ap,aU⟩:=Metric.isOpen_iff.mp Uo p pU
  let c:=r/(2*(‖L‖+1))
  have c0:0<c:=div_pos rp (by positivity)
  let d:=min (a/2) c
  have dp:0<d:=lt_min (half_pos ap) c0
  have da:d<a:=(min_le_left _ _).trans_lt (half_lt_self ap)
  have dc:d≤c:=min_le_right _ _
  refine ⟨closedBall q (r/2),isCompact_closedBall _ _,convex_closedBall _ _,
    (closedBall_subset_ball (half_lt_self rp)).trans rW,d,dp,c,c0,
    (closedBall_subset_ball da).trans aU, ?_,?_⟩
  · intro h x xp hx
    rw [mem_closedBall,dist_eq_norm]
    change ‖L (h x,x)-L (0,p)‖≤r/2
    rw [←map_sub]
    have hb:‖((h x,x)-(0,p):ℝ×V)‖≤c:=by
      change max ‖h x-0‖ ‖x-p‖≤c
      rw [sub_zero,Real.norm_eq_abs,←dist_eq_norm]
      exact max_le hx ((mem_closedBall.mp xp).trans dc)
    have a:‖L ((h x,x)-(0,p))‖≤‖L‖*c:=
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    have eq:(‖L‖+1)*c=r/2:=by
      dsimp only [c]
      field_simp [show ‖L‖+1≠0 by positivity] <;> ring
    exact a.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) c0.le).trans_eq eq)
  · intro y yp x bounds
    have H:‖x-y‖≤3*(d/8):=by
      rw [PiLp.norm_eq_of_L2]
      have sq:∑i:Ix3,‖(x-y) i‖^2≤(3*(d/8))^2:=by
        calc
          _≤∑ _:Ix3,(d/8)^2:=Finset.sum_le_sum (fun i _=>by
            change ‖x i-y i‖^2≤(d/8)^2
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (bounds i) _)
          _≤_:=by
            norm_num [Ix3,Finset.sum_const,nsmul_eq_mul]
            nlinarith only [sq_nonneg (d/8)]
      exact (Real.sqrt_le_sqrt sq).trans_eq (Real.sqrt_sq (by positivity))
    rw [mem_closedBall]
    have b:=dist_triangle x y p
    have a:=mem_closedBall.mp yp
    rw [dist_eq_norm x y] at b
    linarith only [b,a,H,dp]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_true_fixed_alpha_spacetime_room_contains_a_convex_buffer_for_whole_small_event_roofs_and_their_real_spatial_comparison_cubes
