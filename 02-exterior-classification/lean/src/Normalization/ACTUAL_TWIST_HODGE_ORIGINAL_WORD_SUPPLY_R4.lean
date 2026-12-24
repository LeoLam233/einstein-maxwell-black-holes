import TOD2_NORM_ACTUAL_NATIVE_PHASE_LINEAR_RAW_READ_R3
import TOD2_NORM_ACTUAL_NATIVE_KILLING_TWO_EXACT_BLOCK_R3

/-! Actual original f,b,h provide every ordinary time
contraction of *dT, including the vertical d of the twist,
without spending a third jet or a second graph derivative. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4840
set_option maxHeartbeats 4450000
local notation "E" => SpaceModel
local notation "D" => normActualOrdinaryPartial

def normActualNativeTwistCutWords (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ)
    (x:E) (i:Ix4) : ℝ :=
  physicalPointDual
    (normNativePhaseMatrix (normStationaryRawNativeMetric (normActualStationaryRawPhaseField f b h x)))
    (normActualNormalizedKillingTwoOnCut f b x) 1 0 i

theorem norm_actual_twist_all_original_native_first_words :
    ∃d>0,∃C>0,∀(f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ) (x:E)
      (W₀ W₁ W₂:ℝ),0≤W₀→0≤W₁→0≤W₂→W₀≤d→
      NormWeightedCartesianJet f 0 x W₀ W₁ W₂→
      (∀i:Ix3,NormWeightedCartesianJet (fun y=>b y i) (if i=2 then 1 else 0) x W₀ W₁ W₂)→
      (∀i j:Ix3,NormWeightedCartesianJet (fun y=>h y i j) (if i=j then 1 else 0) x W₀ W₁ W₂)→
      ∀i:Ix4,DifferentiableAt ℝ (fun y=>normActualNativeTwistCutWords f b h y i) x ∧
         |normActualNativeTwistCutWords f b h x i|≤C*W₁ ∧
         ∀j:Ix3,|D (fun y=>normActualNativeTwistCutWords f b h y i) (endUnitAxis j) x|≤C*(W₁^2+W₂) := by
  let p₀ := normStationaryRawNullBase
  let g₀ := normStationaryRawNativeMetric p₀
  have neg:(normNativePhaseMatrix g₀).det<0 := by
    rw [show (normNativePhaseMatrix g₀).det= -1 from norm_original_raw_null_base_native_lorentz]
    norm_num
  obtain ⟨a,a0,B,b0,Q⟩ := norm_actual_Hodge_field_native_word_prices g₀ neg
  let L := normActualRawPhaseNativeLinear
  let K := max 1 ‖L‖
  let d := a/K
  have K0 : 0<K := zero_lt_one.trans_le (le_max_left _ _)
  let C := 32*B*K
  refine ⟨d,div_pos a0 K0,C,by positivity,?_⟩
  intro f b h x W₀ W₁ W₂ w0 w1 w2 sd F U H i
  let p := normActualStationaryRawPhaseField f b h
  let g := fun y=>normStationaryRawNativeMetric (p y)
  let A := normActualNormalizedKillingTwoOnCut f b
  obtain ⟨r,cp,dp⟩ := norm_actual_phase_field_from_original_words f b h x W₀ W₁ W₂ w0 w1 F U H
  have M (j:Ix3) := norm_actual_raw_phase_native_value_first_words p x (endUnitAxis j) r W₀ W₁ cp (dp j)
  have ga : g x∈Metric.closedBall g₀ a := by
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    have u : K*W₀≤a := by
      have s := (le_div_iff₀ K0).mp sd
      linarith only [s]
    exact ((M 0).2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) w0)).trans u
  have Kprice (u v:Ix4) := norm_actual_normalized_Killing_two_all_cut_words f b x
    (fun i=>if i=2 then 1 else 0) W₀ W₁ W₂ w1 w2 F U u v
  have X (j:Ix3) := Q g A x (endUnitAxis j) (M j).1 ga
    (fun u v=>(Kprice u v).1.differentiableAt (by decide)) (2*W₁) (2*W₂)
    (fun u v=>(Kprice u v).2.1) (fun u v=>(Kprice u v).2.2 j) 0 i
  refine ⟨(X 0).1,?_,?_⟩
  · have c := (X 0).2.1
    change |normActualNativeTwistCutWords f b h x i|≤16*B*(2*W₁) at c
    have t := mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) ‖L‖) (show 0≤32*B*W₁ by positivity)
    dsimp [C,K] at ⊢
    nlinarith only [c,t]
  · intro j
    have e := (X j).2.2
    change |D (fun y=>normActualNativeTwistCutWords f b h y i) (endUnitAxis j) x|≤
      16*B*(‖fderiv ℝ g x (endUnitAxis j)‖*(2*W₁)+2*W₂) at e
    have gD : ‖fderiv ℝ g x (endUnitAxis j)‖≤K*W₁ :=
      (M j).2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) w1)
    have g2 := mul_le_mul_of_nonneg_right gD (show 0≤2*W₁ by positivity)
    have r2 := mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) ‖L‖) (show 0≤2*W₂ by positivity)
    have u := mul_le_mul_of_nonneg_left (add_le_add g2 r2) (show 0≤16*B by positivity)
    refine e.trans ?_
    calc
      16*B*(‖fderiv ℝ g x (endUnitAxis j)‖*(2*W₁)+2*W₂)≤
        16*B*(K*W₁*(2*W₁)+2*W₂*K) := by simpa only [mul_one] using u
      _=C*(W₁^2+W₂) := by change _=(32*B*K)*(W₁^2+W₂);ring

end
end EMClassification
#print axioms EMClassification.norm_actual_twist_all_original_native_first_words
