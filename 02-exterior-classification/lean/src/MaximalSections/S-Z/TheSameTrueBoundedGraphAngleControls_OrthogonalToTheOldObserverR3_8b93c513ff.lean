import C30RTod5TheTrueUnitObserverAngleControlsItsSameTimelikeGraphSlopesAndPositivePressureInTheActualRimFrameR3
import TOD4_GRAPH_ACTUAL_OBSERVER_PHYSICAL_JETS_R6

namespace EMClassification.Tod4
open Set Function ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem c30rTod5_the_temporal_observer_of_the_actual_written_clock_pairs_with_the_full_same_clock_covector
    (G:Cov2)(τ:SpaceTimeModel→ℝ)(x w:SpaceTimeModel)
    (h:IsUnit (G x).det)(P:0<graphActualClockSquare G τ x):
    chartB G x w (graphActualTemporalObserver G τ x)=
      -(fderiv ℝ τ x w)/Real.sqrt (graphActualClockSquare G τ x) :=by
  unfold graphActualTemporalObserver
  rw [map_smul,smul_eq_mul,actualGraph_clockGradient_written G τ x h]
  rw [Real.rpow_neg P.le,←Real.sqrt_eq_rpow,div_eq_mul_inv]
  ring

/-- The clock used in the annular estimate need not be the one
isolating the true regular spatial columns. Resolve each such
column into its old-normal and perpendicular parts, using its
own signed metric. Both the regular derivative bound and the
lower regular pressure come from the same measured future angle. -/
theorem c30rTod5_the_same_physical_angular_bound_pays_the_regular_graph_slopes_even_when_the_old_observer_has_a_boost
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (B:E→L[ℝ]E→L[ℝ]ℝ)(S:∀ a b,B a b=B b a)
    (pos:∀ V:E,B V V<0→∀ w:E,B V w=0→w≠0→0<B w w)
    (V n K:E)(VN:B V V= -1)(nN:B n n= -1)
    (M b d:ℝ)(bp:0<b)(d₀:0≤d)
    (angle:-B V n∈Icc 1 M)(Kp:b^2≤ -(B K K))(Kobs:|B V K|≤d):
    b≤|B n K| ∧ |B n K|≤2*M*d ∧
    ∀ (X:E)(A C s:ℝ),0≤A→0≤C→|B V X|≤A→B X X+(B V X)^2≤C^2→
      B n (s • K+X)=0 → |s|≤M*(C+A)/b :=by
  have M₁:1≤M:=angle.1.trans angle.2
  have M₀:0≤M:=zero_le_one.trans M₁
  have Kprice:=c30rTod5_the_actual_unit_observer_angle_bounds_its_own_timelike_vertical_pairing_and_all_true_spatial_slopes
    B S pos V n K VN nN M b d bp d₀ angle Kp Kobs
  refine ⟨Kprice.1,Kprice.2.1,?_⟩
  intro X A C s A₀ C₀ a c normal
  let X₀:=X+(B V X) • V
  have Xort:B V X₀=0:=by
    simp only [X₀,map_add,map_smul,smul_eq_mul,VN]
    ring
  have Xsq:B X₀ X₀=B X X+(B V X)^2:=by
    simp only [X₀,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [S X V,VN]
    ring
  have nV:|B V n|≤M:=by rw [abs_of_nonpos (by linarith only [angle.1])];exact angle.2
  have nV':|B n V|≤M:=by rw [S n V];exact nV
  have u:B n ((B n X₀) • n+X₀)=0:=by
    simp only [map_add,map_smul,smul_eq_mul,nN];ring
  have perp:|B n X₀|≤M*C:=by
    have h:=c30rTod5_the_actual_unit_observer_angle_bounds_its_own_timelike_vertical_pairing_and_all_true_spatial_slopes
      B S pos V n n VN nN M 1 M zero_lt_one M₀ angle (by rw [nN];norm_num) nV
    simpa only [div_one] using h.2.2 X₀ C (B n X₀) C₀ Xort (Xsq.trans_le c) u
  have split:B n X=B n X₀-(B V X)*(B n V):=by
    simp only [X₀,map_add,map_smul,smul_eq_mul,add_sub_cancel_right]
  have size:|B n X|≤M*(C+A):=calc
    _=|B n X₀-(B V X)*(B n V)|:=congrArg abs split
    _≤|B n X₀|+|(B V X)*(B n V)|:=by
      rw [sub_eq_add_neg]
      simpa only [abs_neg] using abs_add_le (B n X₀) (-((B V X)*(B n V)))
    _≤M*C+A*M:=add_le_add perp (by
      rw [abs_mul]
      exact mul_le_mul a nV' (abs_nonneg _) A₀)
    _=M*(C+A):=by ring
  have same:B n X= -(s*B n K):=by
    simp only [map_add,map_smul,smul_eq_mul] at normal
    linarith only [normal]
  rw [same,abs_neg,abs_mul] at size
  exact (le_div_iff₀ bp).2 ((mul_le_mul_of_nonneg_left Kprice.1 (abs_nonneg s)).trans size)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_temporal_observer_of_the_actual_written_clock_pairs_with_the_full_same_clock_covector
#print axioms EMClassification.Tod4.c30rTod5_the_same_physical_angular_bound_pays_the_regular_graph_slopes_even_when_the_old_observer_has_a_boost
