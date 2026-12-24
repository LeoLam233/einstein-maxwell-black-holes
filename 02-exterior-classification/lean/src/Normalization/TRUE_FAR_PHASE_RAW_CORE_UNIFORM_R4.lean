import TOD2_NORM_TRUE_RAW_C_ELL_TWIST_C1
import TOD2_NORM_ACTUAL_FAR_LAPSE_SQRT_WEIGHT_R5
import TOD2_NORM_ACTUAL_NULL_OR_TIMELIKE_ORIGINAL_R3

/-! One true normalized end and one uniform far cutoff.
The C¹ status of C, ell and the native twist and the positive
lapse square-root derivatives are consequences of the native
two jets, with the same epsilon and with no extra data. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4830
set_option maxHeartbeats 4800000
local notation "E" => SpaceModel
local notation "D" => normActualOrdinaryPartial

theorem norm_actual_uniform_far_phase_regular_and_positive_lapse
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ) (S K δ:ℝ)
    (k0:0<K) (d0:0<δ)
    (raw:∀x:E,S<‖x‖→let W := fun n:ℝ=>K*‖x‖^(-n-δ:ℝ)
      0<f x ∧ NormWeightedCartesianJet f 0 x (W 0) (W 1) (W 2) ∧
      (∀i:Ix3,NormWeightedCartesianJet (fun y=>b y i) (if i=2 then 1 else 0) x (W 0) (W 1) (W 2)) ∧
      ∀i j:Ix3,NormWeightedCartesianJet (fun y=>h y i j) (if i=j then 1 else 0) x (W 0) (W 1) (W 2)) :
    ∃R≥max S 1,∃A>0,∀x:E,R<‖x‖→
      let p := normActualStationaryRawPhaseField f b h
      (∀i j:Fin 2,ContDiffAt ℝ 1 (fun y=>normActualRawPhaseC (p y) i j) x) ∧
      (∀i:Fin 2,ContDiffAt ℝ 1 (fun y=>normActualNativeEllOfRawWords f b h y i) x) ∧
      (∀i:Ix4,ContDiffAt ℝ 1 (fun y=>normActualNativeTwistCutWords f b h y i) x) ∧
      ∀i:Ix3,|D f (endUnitAxis i) x|≤A*‖x‖^(-1-δ/2:ℝ)*Real.sqrt (f x) := by
  let p := normActualStationaryRawPhaseField f b h
  let p₀ := normStationaryRawNullBase
  let g₀ := normStationaryRawNativeMetric p₀
  have gneg : (normNativePhaseMatrix g₀).det<0 := by
    rw [show (normNativePhaseMatrix g₀).det= -1 from norm_original_raw_null_base_native_lorentz]
    norm_num
  obtain ⟨e,e0,he⟩ := norm_actual_negative_phase_closed_ball g₀ gneg
  obtain ⟨u,u0,hu⟩ := Metric.mem_nhds_iff.mp
    (norm_actual_stationary_raw_smooth_core_isOpen.mem_nhds norm_original_raw_null_base_in_smooth_core)
  let L := max 1 ‖normActualRawPhaseNativeLinear‖
  have l0 : 0<L := zero_lt_one.trans_le (le_max_left _ _)
  let q := min (u/2) (e/L)
  have q0 : 0<q := lt_min (by positivity) (div_pos e0 l0)
  have W : Tendsto (fun r:ℝ=>K*r^(-δ:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop d0).const_mul K
  obtain ⟨R₀,W₀⟩ := eventually_atTop.mp (W.eventually (Iio_mem_nhds q0))
  have axis (i:Ix3) : ‖endUnitAxis i‖≤1 := (norm_original_cartesian_axis_has_unit_norm i).le
  have sq (i:Ix3) : ∃A>0,∀x:E,max 1 (2*S)<‖x‖→
      |D f (endUnitAxis i) x|≤A*‖x‖^(-1-δ/2:ℝ)*Real.sqrt (f x) := by
    apply norm_positive_same_far_lapse_actual_sqrt_weight f S K δ k0 d0 (endUnitAxis i) (axis i)
    intro x hx
    obtain ⟨fp,F,_,_⟩ := raw x hx
    exact ⟨F.reg,fp,by simpa only [neg_zero,zero_sub,sub_zero,abs_of_pos fp] using F.value,F.second i i⟩
  choose A a0 ac using sq
  let C := ∑i:Ix3,A i
  have C0 : 0<C := Finset.sum_pos (fun i _=>a0 i) Finset.univ_nonempty
  let R := max (max S 1) (max R₀ (max 1 (2*S)))
  refine ⟨R,le_max_left _ _,C,C0,?_⟩
  intro x far pp
  let W₀' := K*‖x‖^(-δ:ℝ)
  let W₁ := K*‖x‖^(-1-δ:ℝ)
  let W₂ := K*‖x‖^(-2-δ:ℝ)
  have F₀ : 0≤W₀' := by unfold W₀';positivity
  have F₁ : 0≤W₁ := by unfold W₁;positivity
  have F₂ : 0≤W₂ := by unfold W₂;positivity
  have hx : S<‖x‖ := ((le_max_left S 1).trans (le_max_left _ _)).trans_lt far
  have sm : W₀'≤q := (W₀ ‖x‖ ((le_max_left _ _).trans ((le_max_right _ _).trans far.le))).le
  obtain ⟨_fp,F,B,H⟩ := raw x hx
  have fJ : NormWeightedCartesianJet f 0 x W₀' W₁ W₂ := by simpa only [neg_zero,zero_sub] using F
  have bJ (i:Ix3) : NormWeightedCartesianJet (fun y=>b y i) (if i=2 then 1 else 0) x W₀' W₁ W₂ := by
    simpa only [neg_zero,zero_sub] using B i
  have hJ (i j:Ix3) : NormWeightedCartesianJet (fun y=>h y i j) (if i=j then 1 else 0) x W₀' W₁ W₂ := by
    simpa only [neg_zero,zero_sub] using H i j
  obtain ⟨pR,pV,pW⟩ := norm_actual_phase_field_from_original_words _ _ _ x W₀' W₁ W₂ F₀ F₁ fJ bJ hJ
  have pc : normStationaryRawSmoothCore (p x) := hu (Metric.mem_ball.mpr (by
    rw [dist_eq_norm]
    exact (((pV.trans sm).trans (min_le_left _ _))).trans_lt (by linarith only [u0])))
  have gR := norm_actual_raw_phase_native_value_first_words p x (endUnitAxis 0) pR W₀' W₁ pV (pW 0)
  have gB : normStationaryRawNativeMetric (p x)∈Metric.closedBall g₀ e := by
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    have eL := (le_div_iff₀ l0).mp (sm.trans (min_le_right _ _))
    exact (gR.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) F₀)).trans
      ((mul_comm _ _).trans_le eL)
  refine ⟨(norm_actual_raw_C_ell_twist_C1_on_core _ _ _ x _ _ _ F₁ F₂ fJ bJ hJ pc (he _ gB)).1,
    (norm_actual_raw_C_ell_twist_C1_on_core _ _ _ x _ _ _ F₁ F₂ fJ bJ hJ pc (he _ gB)).2.1,
    (norm_actual_raw_C_ell_twist_C1_on_core _ _ _ x _ _ _ F₁ F₂ fJ bJ hJ pc (he _ gB)).2.2,fun i=>?_⟩
  have c : A i≤C := Finset.single_le_sum (f:=A) (fun j _=>(a0 j).le) (Finset.mem_univ i)
  exact (ac i x (((le_max_right R₀ (max 1 (2*S))).trans (le_max_right _ _)).trans_lt far)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (Real.rpow_nonneg (norm_nonneg _) _)) (Real.sqrt_nonneg _))

end
end EMClassification
#print axioms EMClassification.norm_actual_uniform_far_phase_regular_and_positive_lapse
