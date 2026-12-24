import TOD2_NORM_TRUE_FAR_PHASE_RAW_CORE_UNIFORM_R4

/-! C30R (2.16) and (2.21) share one fixed real two-jet
phase here. This is the uniform native H-input for all
later true height receipts; none of the prices depends on
a chosen far point or a selected height. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option maxRecDepth 4810
set_option maxHeartbeats 4580000
local notation "E" => SpaceModel
local notation "D" => normActualOrdinaryPartial

theorem norm_actual_same_true_phase_all_native_prices
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ) (S K δ:ℝ) (k0:0<K) (d0:0<δ)
    (raw:∀x:E,S<‖x‖→let W := fun n:ℝ=>K*‖x‖^(-n-δ:ℝ)
      0<f x ∧ NormWeightedCartesianJet f 0 x (W 0) (W 1) (W 2) ∧
      (∀i:Ix3,NormWeightedCartesianJet (fun y=>b y i) (if i=2 then 1 else 0) x (W 0) (W 1) (W 2)) ∧
      ∀i j:Ix3,NormWeightedCartesianJet (fun y=>h y i j) (if i=j then 1 else 0) x (W 0) (W 1) (W 2)) :
    ∃R≥max S 1,∃A≥K,1≤A ∧ ∀x:E,R<‖x‖→
      let r := ‖x‖
      let p := normActualStationaryRawPhaseField f b h
      let C := fun y=>normActualRawPhaseC (p y)
      let ell := normActualNativeEllOfRawWords f b h
      let twist := normActualNativeTwistCutWords f b h
      (∀i j:Fin 2,ContDiffAt ℝ 1 (fun y=>C y i j) x ∧
        |C x i j-normPhysicalPlanarQuarterTurn i j|≤A*r^(-δ:ℝ) ∧ |C x i j|≤A ∧
        ∀k:Ix3,|D (fun y=>C y i j) (endUnitAxis k) x|≤A*r^(-1-δ:ℝ)) ∧
      (∀i:Fin 2,ContDiffAt ℝ 1 (fun y=>ell y i) x ∧ |ell x i|≤A*r^(-1-δ:ℝ) ∧
        ∀k:Ix3,|D (fun y=>ell y i) (endUnitAxis k) x|≤A*r^(-2-δ:ℝ)) ∧
      (∀i:Ix4,ContDiffAt ℝ 1 (fun y=>twist y i) x ∧ |twist x i|≤A*r^(-1-δ:ℝ) ∧
        ∀k:Ix3,|D (fun y=>twist y i) (endUnitAxis k) x|≤A*r^(-2-δ:ℝ)) ∧
      (∀i:Ix3,|D f (endUnitAxis i) x|≤A*r^(-1-δ/2:ℝ)*Real.sqrt (f x)) := by
  obtain ⟨R₀,r₀,A,a0,D₀⟩ := norm_actual_original_far_C_ell_D_from_one_raw_phase f b h S K δ k0 d0
    (fun x hx=>(raw x hx).2)
  obtain ⟨R₁,r₁,B,b0,D₁⟩ := norm_actual_uniform_far_phase_regular_and_positive_lapse f b h S K δ k0 d0 raw
  let R := max R₀ R₁
  let T := A+B+K+1
  have aT : A≤T := by unfold T;linarith only [b0,k0]
  have bT : B≤T := by unfold T;linarith only [a0,k0]
  have kT : K≤T := by unfold T;linarith only [a0,b0]
  have t1 : 1≤T := by unfold T;linarith only [a0,b0,k0]
  refine ⟨R,r₀.trans (le_max_left _ _),T,kT,t1,?_⟩
  intro x hx r p C ell twist
  obtain ⟨a,b,c⟩ := D₀ x ((le_max_left _ _).trans_lt hx)
  obtain ⟨d,e,g,q⟩ := D₁ x ((le_max_right _ _).trans_lt hx)
  have pa (k:ℝ) : A*r^k≤T*r^k := mul_le_mul_of_nonneg_right aT (Real.rpow_nonneg (norm_nonneg _) _)
  have pb (k:ℝ) : B*r^k≤T*r^k := mul_le_mul_of_nonneg_right bT (Real.rpow_nonneg (norm_nonneg _) _)
  exact ⟨fun i j=>⟨d i j,(a i j).1.trans (pa _),(a i j).2.1.trans aT,
      fun k=>((a i j).2.2 k).trans (pa _)⟩,
    fun i=>⟨e i,(b i).1.trans (pa _),fun k=>((b i).2 k).trans (pa _)⟩,
    fun i=>⟨g i,(c i).2.1.trans (pa _),fun k=>((c i).2.2 k).trans (pa _)⟩,
    fun i=>(q i).trans (mul_le_mul_of_nonneg_right (pb _) (Real.sqrt_nonneg _))⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_same_true_phase_all_native_prices
