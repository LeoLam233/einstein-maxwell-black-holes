import C30RLead14NativeFiniteOldPriceR2

namespace EMClassification.Tod4
open Set Filter Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff
noncomputable section

private theorem c30rTod5_original_lorentz_written_timelike_vector_is_nonzero_in_its_true_frame
    (G : Cov2) (z v : SpaceTimeModel) (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (F : ∀ a b,chartB G z a b=graphMinkowskiPair (J a) (J b))
    (vU : chartB G z v v= -1) : J v≠0 := by
  intro Z
  rw [F,Z] at vU
  simp [graphMinkowskiPair] at vU

/-- Carry the true angle bound on a receding sphere from its native
observer to the normalized gradient of the one fixed comparison
clock in the same physical Lorentz metric. This does not estimate
the varying height's derivatives, and does not compare observers
belonging to different spacetime metrics. -/
theorem c30rTod5_the_same_original_unit_graph_normal_transfers_its_native_rim_angle_to_the_fixed_future_observer
    (G : Cov2) (z n W V : SpaceTimeModel)
    (S : (G z).transpose=G z)
    (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (F : ∀ a b,chartB G z a b=graphMinkowskiPair (J a) (J b))
    (nU : chartB G z n n= -1) (wU : chartB G z W W= -1)
    (vU : chartB G z V V= -1)
    (nw : 0< -chartB G z n W) (vw : 0< -chartB G z V W) :
    1≤ -chartB G z n V ∧
      -chartB G z n V≤2*(-chartB G z n W)*(-chartB G z V W) := by
  let g := chartB G z
  have sy (u v : SpaceTimeModel) : g u v=g v u :=
    c30rLead14_written_symm_of_same_matrix G z u v
      (fun i j=>congrArg (fun H : Matrix Ix4 Ix4 ℝ=>H j i) S)
  have per (u w : SpaceTimeModel) (hu : g u u= -1) (h : g u w=0) :
      0≤g w w := by
    have U0 := c30rTod5_original_lorentz_written_timelike_vector_is_nonzero_in_its_true_frame G z u J F hu
    have H := c30rLead14_minkowski_causal_perp_written (J u) (J w) U0
      (by rw [←F]; exact hu.trans_le (by norm_num))
      ((F u w).symm.trans h)
    exact (F w w).symm ▸ H
  have o (u w : SpaceTimeModel) (wu : g w w= -1) :
      g w (u-(-g u w) • w)=0 := by
    rw [map_sub,map_smul,smul_eq_mul,sy w u,wu]
    ring
  have p (u w : SpaceTimeModel) (uu : g u u= -1) (wu : g w w= -1) :
      g (u-(-g u w) • w) (u-(-g u w) • w)=(-g u w)^2-1 := by
    simp only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,uu,wu,sy w u]
    ring
  let a := -g n W
  let b := -g V W
  let u := n-a • W
  let v := V-b • W
  have a0 : 0<a := nw
  have b0 : 0<b := vw
  have ab : 0<2*a*b := mul_pos (mul_pos (by norm_num) a0) b0
  have ou : g W u=0 := o n W wU
  have ov : g W v=0 := o V W wU
  have uu : g u u=a^2-1 := p n W nU wU
  have vv : g v v=b^2-1 := p V W vU wU
  have uv : g u v=g n V+a*b := by
    dsimp only [u,v]
    simp only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,wU,sy W V]
    change g n V-a*g V W-b*(g n W-a*g W W)=g n V+a*b
    have na : g n W= -a := by dsimp only [a]; ring
    have vb : g V W= -b := by dsimp only [b]; ring
    rw [na,vb,show g W W= -1 from wU]
    ring
  have mix (t : ℝ) : 0≤b^2*(a^2-1)+t^2*(b^2-1)+2*b*t*(g n V+a*b) := by
    let y := b • u+t • v
    have oy : g W y=0 := by dsimp only [y]; simp [map_add,map_smul,ou,ov]
    have yy := per W y wU oy
    have E : g y y=b^2*(a^2-1)+t^2*(b^2-1)+2*b*t*(g n V+a*b) := by
      dsimp only [y]
      simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,uu,vv,sy v u,uv]
      ring
    rwa [E] at yy
  have nv : 0< -g n V := by
    by_contra! H
    have H' : 0≤g n V := neg_nonpos.mp H
    have M := mul_nonneg ab.le H'
    have R := mix (-a)
    nlinarith only [R,M,sq_pos_of_pos a0,sq_nonneg b]
  constructor
  · let c := -g n V
    have h := per V (n-c • V) vU (o n V vU)
    rw [show g (n-c • V) (n-c • V)=c^2-1 from p n V nU vU] at h
    change 1≤c
    have c0 : 0<c := nv
    by_contra! N
    have E := mul_pos (sub_pos.mpr N) (show 0<c+1 by positivity)
    nlinarith only [E,h]
  · change -g n V≤2*a*b
    by_contra! H
    have m : 0<(2*a*b)*(-g n V-2*a*b) := mul_pos ab (sub_pos.mpr H)
    nlinarith only [mix a,m,sq_nonneg a,sq_nonneg b]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_original_unit_graph_normal_transfers_its_native_rim_angle_to_the_fixed_future_observer
