import C30RLead14AngleRaw
import C30RLead14OriginalTimelikeTiltR3
import TOD4_GRAPH_ACTUAL_CONORMAL_CHORD_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The lossless lower price for a real future-timelike vertical.
There is no dependence on positive lapse for the old Killing field. -/
theorem c30rLead14_actual_future_vertical_has_its_own_uniform_normal_pair_floor
    (G : Cov2) (p n W : SpaceTimeModel)
    (I : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (H : ∀ a b,chartB G p a b=graphMinkowskiPair (I a) (I b))
    (S : ∀ a b,chartB G p a b=chartB G p b a)
    (n₀ : chartB G p n n= -1) (nt : 0<I n 0) (Wt : 0<I W 0)
    (δ : ℝ) (δp : 0<δ) (timelike : chartB G p W W≤ -δ^2) :
    δ≤ -chartB G p n W := by
  let g := chartB G p
  let l := -g n W
  have gW : g W W<0 := timelike.trans_lt (neg_lt_zero.mpr (sq_pos_of_pos δp))
  have lp : 0<l := by
    apply neg_pos.mpr
    rw [H]
    apply graphMinkowski_same_time_pair_negative (I n) (I W) nt Wt
    · rw [←H,n₀]; norm_num
    · rw [←H]; exact gW
  let h := W-l • n
  have hO : g n h=0 := by
    change g n (W-l • n)=0
    rw [map_sub,map_smul,smul_eq_mul,n₀]
    dsimp only [l]; ring
  have hp := c30rLead14_true_observer_orthogonal_screen G p I H n h n₀ hO
  have hE : g h h=g W W+l^2 := by
    change g (W-l • n) (W-l • n)=_
    have gn : g n n= -1 := n₀
    have gs : g W n=g n W := S W n
    simp only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,gn,gs]
    dsimp only [l]; ring
  rw [hE] at hp
  apply (sq_le_sq₀ δp.le lp.le).1
  linarith only [timelike,hp]

/-- Read the positive pressure of the actual regraphed conormal in
the timelike vertical from its original unit normal. The original
Killing lapse may be arbitrarily small; only the permitted tilt is
used here. -/
theorem c30rLead14_bounded_original_normal_pays_the_real_tilted_pressure
    (G : Cov2) (p n W : SpaceTimeModel)
    (I : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (H : ∀ a b,chartB G p a b=graphMinkowskiPair (I a) (I b))
    (S : ∀ a b,chartB G p a b=chartB G p b a)
    (N : chartB G p n n= -1) (nt : 0<I n 0) (Wt : 0<I W 0)
    (δ A L B : ℝ) (δp : 0<δ) (Ap : 0<A) (Lp : 0<L) (Bp : 0<B)
    (timelike : chartB G p W W≤ -δ^2)
    (gBound : ∀ i l,|G p i l|≤A)
    (nBound : actualGraphWrittenCoordinateBound L n)
    (wBound : actualGraphWrittenCoordinateBound B W) :
    let l := -chartB G p n W
    let ξ := (-l⁻¹) • n
    chartB G p ξ W=1 ∧
      (16*A*L*B)⁻¹^2≤ -chartB G p ξ ξ ∧
      -chartB G p ξ ξ ≤ δ⁻¹^2 := by
  intro l ξ
  let g := chartB G p
  have low := c30rLead14_actual_future_vertical_has_its_own_uniform_normal_pair_floor G p n W I H S
    N nt Wt δ δp timelike
  have lp : 0<l := δp.trans_le low
  have upper : l≤16*A*L*B :=
    (neg_le_abs _).trans (actualGraph_observer_bilinear_coordinate_bound G p n W A L B Ap.le Lp.le
      gBound nBound wBound)
  have lN : g n W= -l := by dsimp only [l,g]; ring
  have e : -g ξ ξ=l⁻¹^2 := by
    change -g ((-l⁻¹) • n) ((-l⁻¹) • n)=_
    have gn : g n n= -1 := N
    simp only [map_smul,_root_.smul_apply,smul_eq_mul,gn]; ring
  refine ⟨?_,?_,?_⟩
  · change g ((-l⁻¹) • n) W=1
    rw [map_smul,_root_.smul_apply,smul_eq_mul,lN,neg_mul_neg,inv_mul_cancel₀ lp.ne']
  · rw [e]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (lp.le.trans upper)) (inv_anti₀ lp upper) 2
  · rw [e]
    exact pow_le_pow_left₀ (inv_nonneg.mpr lp.le) (inv_anti₀ δp low) 2

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_actual_future_vertical_has_its_own_uniform_normal_pair_floor
#print axioms EMClassification.Tod4.c30rLead14_bounded_original_normal_pays_the_real_tilted_pressure
