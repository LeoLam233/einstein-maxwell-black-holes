
import TOD2_ANY_END_KID_ACTUAL_NORMAL_AND_RAISED_SHIFT_R3
import TOD2_NORM_AF_MATRIX_R5

/-! The measured lower-Killing limit gives the actual raised shift
and signed unit-normal lapse limit on every far label, not merely
pointwise rays. This is the open spacelike-plane entrance of §4. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceModel

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem OriginalKIDEndContext.actual_original_raised_lapse_shift_limits_uniformly_on_same_far_end
    (Q:OriginalKIDEndContext (M:=M) (S:=S))
    (Tlim:Ix4→ℝ) (R C:ℝ) (C0:0<C)
    (T:∀x:E,R≤‖x‖→‖Q.normOriginalKIDValueVec x-Tlim‖≤C*‖x‖^(-Q.selectedEnd.exponent:ℝ)) :
    let Nlim:= -Tlim 0
    let Ylim:E:=WithLp.toLp 2 (fun i:Ix3=>Tlim i.succ)
    ∃ R'>max Q.R R,∃ K>0,∀ x:E,R'≤‖x‖→
      |Q.actualOriginalEndLapse x-Nlim|+‖Q.actualOriginalEndRaisedShift x-Ylim‖≤
        K*‖x‖^(-Q.selectedEnd.exponent:ℝ) := by
  intro Nlim Ylim
  obtain ⟨R₁,R1,Box⟩:=Q.norm_original_far_selected_chart_supply
  obtain ⟨A,A0,AF⟩:=original_AFFalloff_one_coefficient Q.selectedEnd.af
  let c:=1+max R₁ R
  let P:=‖Tlim‖
  let D:=2*C+6*A*P
  have P0 : 0≤P := norm_nonneg _
  have D0 : 0≤D := by positivity
  refine ⟨c,?_,C+9*D,by linarith only [C0,D0],?_⟩
  · have a : Q.R≤max R₁ R := ((le_max_left _ _).trans R1).trans (le_max_left _ _)
    have b : R≤max R₁ R := le_max_right _ _
    exact (max_le a b).trans_lt (by dsimp [c];linarith)
  intro x X
  let h:=Q.endMetric x
  let y:=Q.actualOriginalEndRaisedShift x
  let w:=‖x‖^(-Q.selectedEnd.exponent:ℝ)
  let U:=Q.normOriginalKIDValueVec x
  have w0 : 0≤w := Real.rpow_nonneg (norm_nonneg _) _
  have tR : R≤‖x‖ := (le_max_right _ _).trans (by dsimp [c] at X;linarith only [X])
  have bR : R₁<‖x‖ := (le_max_left _ _).trans_lt (by dsimp [c] at X;linarith only [X])
  have hx : Q.R<‖x‖ := ((le_max_left _ _).trans R1).trans_lt bR
  have hr : 0<‖x‖ := zero_lt_one.trans ((le_max_right _ _).trans R1 |>.trans_lt bR)
  obtain ⟨_,xO,_,_,inv,close⟩:=Box x bR
  have ha (i j:Ix3) : |h i j-(if i=j then 1 else 0)|≤A*w := by
    have H := (AF x (Q.beyond_original_radius.trans hx) hr).1 i j 0 (by decide)
    rw [norm_iteratedFDeriv_zero] at H
    simpa only [Nat.cast_zero,sub_zero,Real.norm_eq_abs] using H
  have hi := norm_original_cut_metric_inverse_uniform h close
  have invI (i j:Ix3) : |(h⁻¹) i j-(if i=j then 1 else 0)|≤(6*A)*w := by
    exact (norm_original_inverse_near_identity_price h (inv x xO) 2 (A*w) (by norm_num) ha hi i j).trans_eq (by ring)
  have b (a:Ix4) : |U a-Tlim a|≤C*w := by
    have H := norm_le_pi_norm (U-Tlim) a
    exact (by simpa only [Real.norm_eq_abs,Pi.sub_apply] using H.trans (T x tR))
  have p (a:Ix4) : |Tlim a|≤P := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm Tlim a
  have yl (i:Ix3) : |y i-Ylim i|≤3*D*w := by
    let δ:=fun j:Ix3=>if i=j then (1:ℝ) else 0
    have I : (∑j:Ix3,δ j*Tlim j.succ)=Tlim i.succ := by
      simp [δ]
    have Eq : y i-Ylim i=
        ∑j:Ix3,((h⁻¹) i j*(U j.succ-Tlim j.succ)+((h⁻¹) i j-δ j)*Tlim j.succ) := by
      change (∑ j:Ix3,(h⁻¹) i j*U j.succ)-Tlim i.succ=_
      rw [←I,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [Eq]
    calc
      _≤∑j:Ix3,|((h⁻¹) i j*(U j.succ-Tlim j.succ)+((h⁻¹) i j-δ j)*Tlim j.succ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _≤∑_j:Ix3,D*w := by
        apply Finset.sum_le_sum
        intro j _
        have H₁ := mul_le_mul (hi i j) (b j.succ) (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
        have H₂ := mul_le_mul (invI i j) (p j.succ) (abs_nonneg _) (by positivity : 0≤(6*A)*w)
        exact (abs_add_le _ _).trans (by rw [abs_mul,abs_mul]; dsimp [D]; nlinarith only [H₁,H₂])
      _=_ := by simp [mul_assoc]
  have rate : ‖y-Ylim‖≤9*D*w := by
    calc
      _=‖∑ i:Ix3,(y i-Ylim i) • endUnitAxis i‖ :=
        congrArg norm (sum_smul_endUnitAxis (y-Ylim)).symm
      _≤∑ i:Ix3,‖(y i-Ylim i) • endUnitAxis i‖ := norm_sum_le _ _
      _≤∑ _i:Ix3,3*D*w := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul,Real.norm_eq_abs,norm_original_end_axis_unit i,mul_one]
        exact yl i
      _=_ := by simp;ring
  have N : |Q.actualOriginalEndLapse x-Nlim|≤C*w := by
    change |-(U 0)-(-Tlim 0)|≤C*w
    rw [neg_sub_neg,abs_sub_comm]
    exact b 0
  change |Q.actualOriginalEndLapse x-Nlim|+‖y-Ylim‖≤(C+9*D)*w
  exact (add_le_add N rate).trans_eq (by ring)

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.actual_original_raised_lapse_shift_limits_uniformly_on_same_far_end
