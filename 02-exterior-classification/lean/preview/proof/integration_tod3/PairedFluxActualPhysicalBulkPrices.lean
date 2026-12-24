import integration_tod3.SpinActualPairedNativePhysicalSubtraction
import integration_tod3.PairedFluxDefectCoercion
import integration_tod3.SpinActualNativePointwiseNull

/-! The same scalar defect in C30R's finite and exhausted book
pays both the transport residual and the true geometric slots.
The small-n lapse case remains included and both branches use the
same P₂,N derivatives. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function Tod4 SpinClifford PairedGeometry SpinRegularization
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

theorem actual_native_Clifford_cost_nonnegative
    (h : SpatialCov2) (z : SpaceModel→Spin) (τ : SpaceModel→ℝ) (x : SpaceModel) :
    0≤actualNativeFrameSpinEnergyCost h z τ x := by
  unfold actualNativeFrameSpinEnergyCost actualNativeRegSpinA regularizedDefectSq
  refine mul_nonneg (div_nonneg zero_le_one (sq_nonneg _)) (add_nonneg ?_ ?_)
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _=>actual_sqSpin_nonneg _))
  · exact mul_nonneg (by norm_num) (norm_sq3_nonneg _)

theorem actual_physical_slot_threshold_below_one (S : ActualPairSlot) : 0≤S.t ∧ S.t≤4/5 := by
  have s := S.alpha_fits.2.1.trans S.alpha_fits.2.2
  have d := S.δ_pos
  have n := mul_nonneg S.lapse_nonneg d.le
  unfold ActualPairSlot.t
  refine ⟨mul_nonneg (by norm_num) n,mul_le_of_le_one_right (by norm_num) ?_⟩
  unfold ActualPairSlot.ρ at s
  linarith only [s,d]

theorem actual_paired_physical_pointwise_prices
    (S : ActualPairSlot) (K : M3) (X E dp dn dt dv dw : V3) (b v w : ℝ)
    (symm : ∀ i j,K i j=K j i) (trace0 : K 0 0+K 1 1+K 2 2=0)
    (K_eq : matrixSq K=S.K₂) (W_eq : sq3 X+b^2=S.W₀)
    (hp : dp=S.n • E-cross3 X S.magnetic)
    (hn : dn=S.p • E-matrixAt K X-b • S.magnetic-pRaw S.a S.j S.E₁ S.B₁-
        (S.n/2) • cross3 X S.c)
    (D : dt=(4/5*S.δ) • (dn-S.σ • dp)) (P : 0<v^2+w^2) :
    let R := Ractual S E X dt b v w dv dw
    0≤R ∧ scalarGradError v dv (EPlus S E X b)≤150*R ∧
      (v^2+w^2)*defectQuadratic S≤(195*commonDefectWeight S)*R := by
  intro R
  have T := actual_physical_slot_threshold_below_one S
  have t1 : S.t<1 := T.2.trans_lt (by norm_num)
  have G := actual_sourceG_controls S K X E dp dn b symm trace0 K_eq W_eq hp hn
  dsimp only at G
  rw [←D] at G
  obtain ⟨U,V⟩ := same_actual_R_control S E X dt dv dw b v w P G.1 G.2
  have r₀ : 0≤R := by
    have a : 0≤scalarGradError v dv (EPlus S E X b) := norm_sq3_nonneg _
    linarith only [U,a]
  have d₀ : 0≤commonDefectWeight S := by
    obtain ⟨p,_⟩ := exact_H_defect_coercivity S le_rfl t1.le
    obtain ⟨q,_⟩ := exact_H_defect_coercivity S t1.le (z:=1) le_rfl
    exact (add_pos p q).le
  refine ⟨r₀,U,?_⟩
  by_cases bx : S.t*(v^2+w^2)≤v^2-w^2
  · let z := (v^2-w^2)/(v^2+w^2)
    have l : S.t≤z := (le_div_iff₀ P).mpr bx
    have u : z≤1 := (div_le_iff₀ P).mpr (by nlinarith only [sq_nonneg w])
    have a := mul_le_mul_of_nonneg_left (actual_interval_coercive S t1 l u) P.le
    rw [ite_eq_left bx] at V
    change (v^2+w^2)*S.H z≤R at V
    have Dp := mul_le_mul_of_nonneg_left V d₀
    have Q : (v^2+w^2)*defectQuadratic S≤commonDefectWeight S*R := by
      calc
        _≤(v^2+w^2)*(commonDefectWeight S*S.H z) := a
        _=commonDefectWeight S*((v^2+w^2)*S.H z) := by ring
        _≤_ := Dp
    exact Q.trans (mul_le_mul_of_nonneg_right (by nlinarith only [d₀]) r₀)
  · have a := mul_le_mul_of_nonneg_left (actual_interval_coercive S t1 le_rfl t1.le) P.le
    rw [ite_eq_right bx] at V
    change ((v^2+w^2)*S.H S.t)/195≤R at V
    have V' : (v^2+w^2)*S.H S.t≤195*R := by
      have h := (div_le_iff₀ (by norm_num : (0:ℝ)<195)).mp V
      rwa [mul_comm R] at h
    calc
      _≤(v^2+w^2)*(commonDefectWeight S*S.H S.t) := a
      _=commonDefectWeight S*((v^2+w^2)*S.H S.t) := by ring
      _≤commonDefectWeight S*(195*R) := mul_le_mul_of_nonneg_left V' d₀
      _=(195*commonDefectWeight S)*R := by ring

#print axioms actual_native_Clifford_cost_nonnegative
#print axioms actual_physical_slot_threshold_below_one
#print axioms actual_paired_physical_pointwise_prices
end
end EMClassification.Tod3.SwitchedFlux