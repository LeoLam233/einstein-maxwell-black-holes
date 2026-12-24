import C30RLead14FutureClockOrientationR3
import C30RLead14FixedActualRegraphR2
import C30RLead14WrittenConnectionR2
import TOD4_GRAPH_ACTUAL_OBSERVER_COORDINATE_PRICE_R4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem c30rLead14_written_time_axis_square_is_the_true_inverse_slot
    (G : Cov2) (p : SpaceTimeModel) :
    graphActualClockSquare G (axisRead 0) p= -((G p)⁻¹ 0 0) := by
  have c (i : Ix4) : graphActualClockCovector (axisRead 0) p i = if (0:Ix4)=i then 1 else 0 := by
    unfold graphActualClockCovector chartPartial
    rw [ContinuousLinearMap.fderiv]
    rfl
  have a : graphActualClockGradient G (axisRead 0) p 0=(G p)⁻¹ 0 0 := by
    change (∑ i : Ix4,(G p)⁻¹ 0 i*graphActualClockCovector (axisRead 0) p i)=_
    simp only [c,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ n
      simp [n.symm]
    · simp
  unfold graphActualClockSquare
  simp only [c,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_eq_single 0,ite_eq_left rfl,a]
  · intro i _ n
    simp [n.symm]
  · simp

theorem c30rLead14_own_temporal_clock_chooses_one_genuine_constant_tilt
    (G : Cov2) (p : SpaceTimeModel) (D : IsUnit (G p).det) (T : (G p)⁻¹ 0 0<0) :
    ∃ v : SpaceModel, chartB G p (actualAxisRepack.symm (1,v)) (actualAxisRepack.symm (1,v))<0 := by
  let σ : SpaceTimeModel→ℝ := axisRead 0
  let Q := graphActualClockSquare G σ p
  let n := graphActualTemporalObserver G σ p
  have q0 : 0<Q := by
    change 0<graphActualClockSquare G (axisRead 0) p
    rw [c30rLead14_written_time_axis_square_is_the_true_inverse_slot]
    exact neg_pos.mpr T
  have unit : chartB G p n n = -1 := actualGraph_temporalObserver_unit G σ p D q0
  have e := c30rLead14_actual_clock_observer_pairs_with_the_original_clock G σ p n D
  change chartB G p n n= -Q^(-(1/2):ℝ)*fderiv ℝ σ p n at e
  have dt : fderiv ℝ σ p n=n 0 := by
    unfold σ
    rw [ContinuousLinearMap.fderiv]
    rfl
  have n0 : 0<n 0 := by
    rw [dt,unit] at e
    by_contra! c
    have absurd := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Real.rpow_pos_of_pos q0 (-(1/2):ℝ)).le) c
    linarith only [e,absurd]
  let W := (n 0)⁻¹ • n
  let v := (actualAxisRepack W).2
  have w0 : (actualAxisRepack W).1=1 := by
    change (n 0)⁻¹ * n 0=1
    exact inv_mul_cancel₀ n0.ne'
  have wR : actualAxisRepack.symm (1,v)=W := by
    apply actualAxisRepack.injective
    rw [actualAxisRepack.apply_symm_apply]
    exact Prod.ext w0.symm rfl
  refine ⟨v,?_⟩
  rw [wR]
  change chartB G p ((n 0)⁻¹ • n) ((n 0)⁻¹ • n)<0
  simp only [map_smul,_root_.smul_apply,smul_eq_mul,unit]
  nlinarith only [sq_pos_of_pos (inv_pos.mpr n0)]

/-- The actual covariant and inverse chart, and its temporal observer,
bound the genuine normal from the already proved angle. This is the
same coordinate norm used by the real fixed-regraph lemma. -/
theorem c30rLead14_real_weighted_angle_pays_coordinate_price_for_its_normal
    (G : Cov2) (p V n : SpaceTimeModel) (gU : IsUnit (G p).det) (gS : (G p).transpose=G p)
    (C : ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,chartB G p a b=graphMinkowskiPair (J a) (J b))
    (vUnit : chartB G p V V= -1) (nUnit : chartB G p n n= -1)
    (C₀ C₁ M : ℝ) (M0 : 0≤M)
    (vBound : actualGraphWrittenCoordinateBound C₁ V) (gBound : ∀ i,|((G p)⁻¹) i i|≤C₀)
    (A : 0≤ -chartB G p V n) (B : -chartB G p V n≤M) :
    actualGraphWrittenCoordinateBound (Real.sqrt (2*(C₀+2*C₁^2))*M) n := by
  obtain ⟨J,R⟩ := C
  let q := -chartB G p V n
  have V0 : V≠0 := by
    intro z
    simp [z] at vUnit
  have nJ : J V≠0 := fun e=>V0 (J.injective (e.trans J.map_zero.symm))
  have eval (a b : SpaceTimeModel) : frameTwoEval (G p) a.ofLp b.ofLp=chartB G p a b := by
    rw [frameTwoEval_read,chartB_eval]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    change a i*b l*G p i l=G p i l*(a i*b l)
    ring
  have ortho (x : Ix4→ℝ) (X : frameTwoEval (G p) V.ofLp x=0) : 0≤frameTwoEval (G p) x x := by
    let w : SpaceTimeModel := WithLp.toLp 2 x
    change frameTwoEval (G p) V.ofLp w.ofLp=0 at X
    change 0≤frameTwoEval (G p) w.ofLp w.ofLp
    rw [eval,R] at X ⊢
    have L : graphMinkowskiPair (J V) (J V)≤0 := by rw [←R,vUnit]; norm_num
    exact c30rLead14_minkowski_causal_perp_written (J V) (J w) nJ L X
  have hV : frameTwoEval (G p) V.ofLp V.ofLp= -1 := (eval V V).trans vUnit
  have hN : frameTwoEval (G p) n.ofLp n.ofLp= -1 := (eval n n).trans nUnit
  have JN : frameTwoEval (G p) V.ofLp n.ofLp= -q := by rw [eval]; exact (neg_neg _).symm
  intro i
  let P := C₀+2*C₁^2
  have P0 : 0≤P := add_nonneg ((abs_nonneg _).trans (gBound i)) (by positivity)
  have e := actualGraph_observer_coordinate_price (G p) V.ofLp n.ofLp i C₀ C₁
    gU gS hV ortho (gBound i) (vBound i)
  rw [hN,JN] at e
  have pQ : q^2≤M^2 := (sq_le_sq₀ A M0).mpr B
  have w : (n i)^2≤(2*P)*M^2 := by
    have r : -1+2*(-q)^2≤2*M^2 := by nlinarith only [pQ]
    exact e.trans ((mul_le_mul_of_nonneg_left r P0).trans_eq (by ring))
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) M0)
  rw [sq_abs,mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) P0)]
  exact w

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_own_temporal_clock_chooses_one_genuine_constant_tilt
#print axioms EMClassification.Tod4.c30rLead14_real_weighted_angle_pays_coordinate_price_for_its_normal
