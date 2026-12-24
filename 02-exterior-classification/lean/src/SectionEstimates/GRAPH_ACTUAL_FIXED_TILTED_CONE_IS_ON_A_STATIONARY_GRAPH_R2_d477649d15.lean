import TOD4_TOD5_GRAPH_ACTUAL_STATIONARY_CUT_CONORMAL_ON_THE_GRAPH_PAYS_ONE_FIXED_TILTED_REGRAPH_R3
import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_SAME_TILTED_ORBIT_ENTRY

open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

abbrev ActualStationaryNativeBilinear :=
  (SpaceModel×ℝ)→L[ℝ](SpaceModel×ℝ)→L[ℝ]ℝ

/-- Negating the actual synchronized unit normal covector
and dividing by its strictly positive original Killing lapse
gives exactly the original stationary level differential.
This division preserves sign, even for lapses tending to zero. -/
theorem actualGraph_actual_unit_normal_pays_stationary_height_conormal_exactly
    (g : ActualStationaryNativeBilinear) (n : SpaceModel×ℝ)
    (u : SpaceModel→ℝ) (x t : SpaceModel×ℝ)
    (D : DifferentiableAt ℝ u x.1)
    (orth : ∀ h : SpaceModel,g n (h,fderiv ℝ u x.1 h)=0)
    (lapse : 0< -g n (0,1)) (v : SpaceModel×ℝ) :
    fderiv ℝ (actualGraphStationaryNativeLevel u) (x.1,t.2) v=
      (-g n v)/(-g n (0,1)) := by
  let h := v.2-fderiv ℝ u x.1 v.1
  have E : v=h•((0,1):SpaceModel×ℝ)+(v.1,fderiv ℝ u x.1 v.1) := by
    apply Prod.ext
    · simp
    · change v.2=h*1+fderiv ℝ u x.1 v.1
      dsimp [h]
      ring
  have p : g n v=h*g n (0,1) := by
    calc
      _ = g n (h•((0,1):SpaceModel×ℝ)+(v.1,fderiv ℝ u x.1 v.1)) := congrArg (g n) E
      _ = _ := by rw [map_add,map_smul,orth,add_zero,smul_eq_mul]
  have q := (actualGraph_same_stationary_level_differential_is_constant_along_each_true_orbit u x.1 t.2 D).fderiv
  rw [q]
  change h=(-g n v)/(-g n (0,1))
  rw [p]
  have nz : g n (0,1)≠0 := (neg_pos.mp lapse).ne
  symm
  apply (div_eq_iff (neg_ne_zero.mpr nz)).mpr
  ring

/-- A fixed regular timelike tilted column may be compared with
a reference observer using only an on-graph continuous covector
bound. The true spatial tilt price is uniform when these bounds
are uniform; there is no lower bound required for the original
Killing lapse. -/
theorem actualGraph_actual_unit_normal_controls_fixed_tilted_vertical_and_spatial_cone
    (g : ActualStationaryNativeBilinear) (n W : SpaceModel×ℝ)
    (u : SpaceModel→ℝ) (x : SpaceModel) (t : ℝ)
    (ud : DifferentiableAt ℝ u x)
    (orth : ∀ h : SpaceModel,g n (h,fderiv ℝ u x h)=0)
    (lapse : 0< -g n (0,1))
    (D : (ℝ×SpaceModel)→L[ℝ](SpaceModel×ℝ))
    (η B L : ℝ) (η0 : 0<η)
    (Wη : η≤ -g n W)
    (small : ‖g n‖*‖D (1,0)-W‖≤η/2)
    (space : ∀ h : SpaceModel,‖g n (D (0,h))‖≤B*‖h‖)
    (L0 : 0≤L) (LB : B≤L*(η/2)) :
    0<fderiv ℝ (actualGraphStationaryNativeLevel u) (x,t) (D (1,0)) ∧
    ∀ h : SpaceModel,0≤fderiv ℝ (actualGraphStationaryNativeLevel u) (x,t) (D (L*‖h‖,h)) := by
  let P := g n
  have W' : |P (D (1,0))-P W|≤η/2 := by
    rw [←map_sub,←Real.norm_eq_abs]
    exact (P.le_opNorm _).trans small
  have M : η/2≤ -P (D (1,0)) := by
    dsimp only [P] at W' Wη ⊢
    linarith only [Wη,(abs_le.mp W').2]
  have df (v : SpaceModel×ℝ) :
      fderiv ℝ (actualGraphStationaryNativeLevel u) (x,t) v=(-P v)/(-P (0,1)) :=
    actualGraph_actual_unit_normal_pays_stationary_height_conormal_exactly g n u (x,t) (x,t) ud orth lapse v
  refine ⟨?_,fun h=>?_⟩
  · rw [df]
    exact div_pos ((half_pos η0).trans_le M) lapse
  · have V : ((L*‖h‖,h):ℝ×SpaceModel)=(L*‖h‖)•((1,0):ℝ×SpaceModel)+(0,h) := by
      apply Prod.ext
      · simp [smul_eq_mul]
      · simp
    have M' := mul_le_mul_of_nonneg_left M (mul_nonneg L0 (norm_nonneg h))
    have H := le_trans (le_abs_self (P (D (0,h)))) (by simpa only [Real.norm_eq_abs] using space h)
    have LB' := mul_le_mul_of_nonneg_right LB (norm_nonneg h)
    rw [df,V,map_add,map_smul,map_add,map_smul,smul_eq_mul]
    apply div_nonneg _ lapse.le
    change 0≤ -((L*‖h‖)*P (D (1,0))+P (D (0,h)))
    nlinarith only [M',H,LB']

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_actual_unit_normal_pays_stationary_height_conormal_exactly
#print axioms EMClassification.Tod4.actualGraph_actual_unit_normal_controls_fixed_tilted_vertical_and_spatial_cone

