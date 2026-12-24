import C30RLead14ActualPressureRoomR3
import TOD4_GRAPH_APPENDIX_FULL_JET_SECANT_R3

namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section

theorem c30rLead14_true_Lipschitz_graph_owns_its_own_full_slope_bound
    (u : SpaceModel→ℝ) (x : SpaceModel) (O : Set SpaceModel) (Ou : IsOpen O) (X : x∈O)
    (L : NNReal) (lip : LipschitzOnWith L u O) :
    ‖(actualGraphFullJetDisplay u x).2.2‖≤(L:ℝ) := by
  change ‖horizonWrittenDualVector (fderiv ℝ u x)‖≤_
  rw [horizon_written_dual_vector_norm]
  exact norm_fderiv_le_of_lipschitzOn ℝ (Ou.mem_nhds X) lip

set_option maxHeartbeats 0 in
/-- For the actual regraphs, shrinking the receiving ball and taking a
tail puts the same physical heights and gradients in one compact convex
chamber. The graph is not frozen at an approximate center; the height
price is read from its own moving roots. -/
theorem c30rLead14_same_moving_actual_roots_fit_one_fixed_parameter_pressure_chamber
    (G : ℝ→Cov2) (W : Set (ℝ×SpaceTimeModel)) (Wo : IsOpen W)
    (gS : ∀ i l,ContDiffOn ℝ ∞ (fun q : ℝ×SpaceTimeModel=>G q.1 q.2 i l) W)
    (gD : ∀ q∈W,(G q.1 q.2).det<0)
    (V : SpaceTimeModel→SpaceTimeModel) (s h : ℝ) (x : SpaceModel)
    (W₀ : (s,actualAxisRepack.symm (h,x))∈W)
    (S : (G s (actualAxisRepack.symm (h,x))).transpose=G s (actualAxisRepack.symm (h,x)))
    (C : ChartCone (G s) ((fun q=>(s,q)) ⁻¹' W) V)
    (T : chartB (G s) (actualAxisRepack.symm (h,x)) (eAxis 0) (eAxis 0)<0)
    (w : ℕ→SpaceModel→ℝ) (ell : NNReal) (ρ m : ℝ) (ρ0 : 0<ρ) (m0 : 0<m)
    (t b : ℕ→ℝ) (a : ℕ→SpaceModel)
    (tL : Tendsto t atTop (𝓝 s)) (aL : Tendsto a atTop (𝓝 x)) (bL : Tendsto b atTop (𝓝 h))
    (data : ∀ᶠ n in atTop,LipschitzOnWith ell (w n) (ball x ρ) ∧
      ContDiffOn ℝ 1 (w n) (ball x ρ) ∧ w n (a n)=b n ∧
      ∀ y∈ball x ρ,m≤actualGraphNativeFullJetPressure (G (t n)) (actualGraphFullJetDisplay (w n) y)) :
    ∃ (R d d₁ B r : ℝ) (K : Set ActualGraphFullJet) (O : Opens ActualGraphParameterJet),
      0<R∧R≤1∧3*R<d∧d<d₁∧0<r∧
      IsCompact K∧Convex ℝ K∧MapsTo actualGraphNativeFullJetParameterEvent O W∧
      (∀ z∈O,0<actualGraphNativeFullJetPressure (G z.1) z.2)∧closedBall s r×ˢK⊆O∧
      ∀ᶠ n in atTop,t n∈closedBall s r∧
        LipschitzOnWith ell (w n) (ball x d₁)∧ContDiffOn ℝ 1 (w n) (ball x d₁)∧
        (∀ y∈closedBall x d,|w n y|≤B)∧
        MapsTo (actualGraphFullJetDisplay (w n)) (closedBall x d) K := by
  obtain ⟨r,K,O,r0,Kc,Kv,Map,positive,J,_,fit⟩ :=
    c30rLead14_true_tilted_lorentz_cone_supplies_the_parameter_pressure_chamber
      G W Wo gS gD s h x W₀ S V C T m (ell:ℝ) m0
  let E : ℝ := ell
  have E0 : 0≤E := ell.coe_nonneg
  let d₁ := min (ρ/2) (r/(8*(E+1)))
  let d := d₁/2
  let R := min 1 (d/4)
  have d₁0 : 0<d₁ := lt_min (half_pos ρ0) (div_pos r0 (by positivity))
  have d0 : 0<d := half_pos d₁0
  have R0 : 0<R := lt_min zero_lt_one (div_pos d0 (by norm_num))
  have R1 : R≤1 := min_le_left _ _
  have R4 : R≤d/4 := min_le_right _ _
  have Rd : 3*R<d := by linarith only [R4,d0]
  have dd₁ : d<d₁ := half_lt_self d₁0
  have d₁ρ : d₁<ρ := (min_le_left _ _).trans_lt (half_lt_self ρ0)
  have d₁r : d₁*(8*(E+1))≤r :=
    (le_div_iff₀ (show (0:ℝ)<8*(E+1) by positivity)).1 (min_le_right _ _)
  have d₁r' : d₁≤r := by
    have h := mul_le_mul_of_nonneg_left (show (1:ℝ)≤8*(E+1) by linarith only [E0]) d₁0.le
    rw [mul_one] at h
    exact h.trans d₁r
  have qB : 2*E*d₁≤r/4 := by
    have h := mul_nonneg d₁0.le (show 0≤(8:ℝ) by norm_num)
    linarith only [d₁r,h]
  have sub : ball x d₁⊆ball x ρ := ball_subset_ball d₁ρ.le
  refine ⟨R,d,d₁,|h|+r,r,K,O,R0,R1,Rd,dd₁,r0,Kc,Kv,Map,positive,J,?_⟩
  filter_upwards [data,tL.eventually (ball_mem_nhds s r0),aL.eventually (ball_mem_nhds x d₁0),
    bL.eventually (ball_mem_nhds h (half_pos r0))] with n D tn an bn
  have np : t n∈closedBall s r := ball_subset_closedBall tn
  have bp : |b n-h|<r/2 := by
    simpa only [mem_ball,Real.dist_eq] using bn
  have near (y : SpaceModel) (Y : y∈closedBall x d) : y∈ball x d₁ :=
    mem_ball.mpr ((mem_closedBall.mp Y).trans_lt dd₁)
  have P (y : SpaceModel) (Y : y∈closedBall x d) : |w n y-h|≤r := by
    have dy : dist y (a n)≤2*d₁ := by
      have t := dist_triangle y x (a n)
      have da := mem_ball.mp an
      rw [dist_comm (a n) x] at da
      linarith only [t,da,mem_closedBall.mp Y,dd₁]
    have lip := D.1.dist_le_mul y (sub (near y Y)) (a n) (sub an)
    rw [Real.dist_eq,D.2.2.1] at lip
    have price := lip.trans ((mul_le_mul_of_nonneg_left dy E0).trans
      ((show E*(2*d₁)=2*E*d₁ by ring).trans_le qB))
    calc
      _ = |(w n y-b n)+(b n-h)| := by congr 1; ring
      _ ≤ |w n y-b n|+|b n-h| := abs_add_le _ _
      _ ≤ r := by linarith only [price,bp,r0]
  refine ⟨np,D.1.mono sub,D.2.1.mono sub,?_,?_⟩
  · intro y Y
    calc
      _ = |(w n y-h)+h| := by congr 1; ring
      _ ≤ |w n y-h|+|h| := abs_add_le _ _
      _ ≤ _ := by linarith only [P y Y]
  · intro y Y
    have xy : y∈closedBall x r := (closedBall_subset_closedBall (dd₁.le.trans d₁r')) Y
    have vy : w n y∈closedBall h r := by simpa only [mem_closedBall,Real.dist_eq] using P y Y
    have py : horizonWrittenDualVector (fderiv ℝ (w n) y)∈closedBall 0 E := by
      rw [mem_closedBall,dist_zero_right]
      exact c30rLead14_true_Lipschitz_graph_owns_its_own_full_slope_bound (w n) y (ball x ρ)
        isOpen_ball (sub (near y Y)) ell D.1
    exact fit (t n) np y xy (w n y) vy (horizonWrittenDualVector (fderiv ℝ (w n) y)) py
      (D.2.2.2 y (sub (near y Y)))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_same_moving_actual_roots_fit_one_fixed_parameter_pressure_chamber
