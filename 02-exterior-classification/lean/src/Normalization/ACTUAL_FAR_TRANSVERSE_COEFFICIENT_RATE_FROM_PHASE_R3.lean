import TOD2_NORM_ACTUAL_TWIST_HODGE_ORIGINAL_WORD_SUPPLY_R4
import TOD2_NORM_ACTUAL_C_ELL_ORIGINAL_WORD_SUPPLY_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The rates for C-J, ell, and D in C30R are now
produced together from the same raw stationary phase.
The cutoff and constants are chosen before any eventual
height is selected. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators Topology ContDiff
noncomputable section
set_option maxRecDepth 4850
set_option maxHeartbeats 4650000
local notation "E" => SpaceModel
local notation "D" => normActualOrdinaryPartial

theorem norm_actual_original_far_C_ell_D_from_one_raw_phase
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ) (R K δ:ℝ)
    (k0:0<K) (d0:0<δ)
    (phase:∀x:E,R<‖x‖→
      let W := fun n:ℝ=>K*‖x‖^(-n-δ:ℝ)
      NormWeightedCartesianJet f 0 x (W 0) (W 1) (W 2) ∧
      (∀i:Ix3,NormWeightedCartesianJet (fun y=>b y i) (if i=2 then 1 else 0) x (W 0) (W 1) (W 2)) ∧
      ∀i j:Ix3,NormWeightedCartesianJet (fun y=>h y i j) (if i=j then 1 else 0) x (W 0) (W 1) (W 2)) :
    ∃S≥max R 1,∃C>0,∀x:E,S<‖x‖→
      let p := normActualStationaryRawPhaseField f b h
      let Cₛ := fun y=>normActualRawPhaseC (p y)
      let ell := normActualNativeEllOfRawWords f b h
      let ωphys := normActualNativeTwistCutWords f b h
      (∀i j:Fin 2,|Cₛ x i j-normPhysicalPlanarQuarterTurn i j|≤C*‖x‖^(-δ:ℝ) ∧
        |Cₛ x i j|≤C ∧ ∀k:Ix3,|D (fun y=>Cₛ y i j) (endUnitAxis k) x|≤C*‖x‖^(-1-δ:ℝ)) ∧
      (∀i:Fin 2,|ell x i|≤C*‖x‖^(-1-δ:ℝ) ∧
        ∀k:Ix3,|D (fun y=>ell y i) (endUnitAxis k) x|≤C*‖x‖^(-2-δ:ℝ)) ∧
      ∀i:Ix4,DifferentiableAt ℝ (fun y=>ωphys y i) x ∧ |ωphys x i|≤C*‖x‖^(-1-δ:ℝ) ∧
        ∀k:Ix3,|D (fun y=>ωphys y i) (endUnitAxis k) x|≤C*‖x‖^(-2-δ:ℝ) := by
  obtain ⟨d₁,e₁,A,a0,H⟩ := norm_actual_C_ell_all_original_first_word_prices
  obtain ⟨d₂,e₂,B,b0,J⟩ := norm_actual_twist_all_original_native_first_words
  let d := min d₁ d₂
  have dpos : 0<d := lt_min e₁ e₂
  have L : Tendsto (fun r:ℝ=>K*r^(-δ:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop d0).const_mul K
  obtain ⟨R',rd⟩ := eventually_atTop.mp (L.eventually (Iio_mem_nhds dpos))
  let S := max (max R 1) R'
  let C := A+18*A*(1+K+K^2)+B*(1+K+K^2)
  have c0 : 0<C := by positivity
  refine ⟨S,le_max_left _ _,C,c0,?_⟩
  intro x hx p Cₛ ell ωphys
  let r := ‖x‖
  have r1 : 1≤r := ((le_max_right R 1).trans (le_max_left _ _)).trans hx.le
  have rpos : 0<r := zero_lt_one.trans_le r1
  let W₀ := K*r^(-δ:ℝ)
  let W₁ := K*r^(-1-δ:ℝ)
  let W₂ := K*r^(-2-δ:ℝ)
  have pos (t:ℝ) : 0≤r^t := Real.rpow_nonneg rpos.le _
  have w0 : 0≤W₀ := mul_nonneg k0.le (pos _)
  have w1 : 0≤W₁ := mul_nonneg k0.le (pos _)
  have w2 : 0≤W₂ := mul_nonneg k0.le (pos _)
  have ws : W₀≤d := (rd r ((le_max_right _ _).trans hx.le)).le
  obtain ⟨F,U,G⟩ := phase x (((le_max_left R 1).trans (le_max_left _ _)).trans_lt hx)
  have fi : NormWeightedCartesianJet f 0 x W₀ W₁ W₂ := by simpa only [neg_zero,zero_sub] using F
  have ub (i:Ix3) : NormWeightedCartesianJet (fun y=>b y i) (if i=2 then 1 else 0) x W₀ W₁ W₂ := by
    simpa only [neg_zero,zero_sub] using U i
  have gh (i j:Ix3) : NormWeightedCartesianJet (fun y=>h y i j) (if i=j then 1 else 0) x W₀ W₁ W₂ := by
    simpa only [neg_zero,zero_sub] using G i j
  have R₁' := H f b h x W₀ W₁ W₂ w0 w1 w2 (ws.trans (min_le_left _ _)) fi ub gh
  have R₂' := J f b h x W₀ W₁ W₂ w0 w1 w2 (ws.trans (min_le_right _ _)) fi ub gh
  have Sq : W₁^2+W₂≤(K^2+K)*r^(-2-δ:ℝ) := by
    have dec := Real.rpow_le_rpow_of_exponent_le r1 (show -1-δ+(-1-δ)≤-2-δ by linarith only [d0])
    calc
      _=K^2*r^(-1-δ+(-1-δ):ℝ)+K*r^(-2-δ:ℝ) := by
        unfold W₁ W₂
        rw [mul_pow,pow_two (r^(-1-δ:ℝ)),←Real.rpow_add rpos]
      _≤K^2*r^(-2-δ:ℝ)+K*r^(-2-δ:ℝ) := add_le_add (mul_le_mul_of_nonneg_left dec (sq_nonneg K)) le_rfl
      _=_ := by ring
  have a : A≤C := by
    dsimp [C]
    linarith only [show 0≤18*A*(1+K+K^2) by positivity,show 0≤B*(1+K+K^2) by positivity]
  have ak : A*K≤C := by
    dsimp [C]
    nlinarith only [mul_nonneg b0.le (show 0≤1+K+K^2 by positivity),a0,k0,sq_nonneg K,
      mul_nonneg a0.le (sq_nonneg K),mul_nonneg a0.le k0.le]
  have e1 : 18*A*K≤C := by
    dsimp [C]
    nlinarith only [mul_nonneg b0.le (show 0≤1+K+K^2 by positivity),a0,
      mul_nonneg a0.le (sq_nonneg K)]
  have e2 : 18*A*(K^2+K)≤C := by
    dsimp [C]
    nlinarith only [mul_nonneg b0.le (show 0≤1+K+K^2 by positivity),a0]
  have b1 : B*K≤C := by
    dsimp [C]
    nlinarith only [b0,a0,mul_nonneg b0.le (sq_nonneg K),
      mul_nonneg a0.le (show 0≤1+K+K^2 by positivity)]
  have b2 : B*(K^2+K)≤C := by
    dsimp [C]
    nlinarith only [b0,a0,mul_nonneg a0.le (show 0≤1+K+K^2 by positivity)]
  refine ⟨?_,?_,?_⟩
  · intro i j
    obtain ⟨V,base,drv⟩ := R₁'.1 i j
    refine ⟨V.trans ?_,base.trans a,fun k=>(drv k).trans ?_⟩
    · unfold W₀
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right ak (pos (-δ))
    · unfold W₁
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right ak (pos (-1-δ))
  · intro i
    obtain ⟨V,drv⟩ := R₁'.2 i
    refine ⟨V.trans ?_,fun k=>(drv k).trans ?_⟩
    · unfold W₁
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right e1 (pos (-1-δ))
    · calc
        _≤(18*A)*((K^2+K)*r^(-2-δ:ℝ)) := mul_le_mul_of_nonneg_left Sq (by positivity)
        _=(18*A*(K^2+K))*r^(-2-δ:ℝ) := by ring
        _≤_ := mul_le_mul_of_nonneg_right e2 (pos (-2-δ))
  · intro i
    obtain ⟨reg,V,drv⟩ := R₂' i
    refine ⟨reg,V.trans ?_,fun k=>(drv k).trans ?_⟩
    · unfold W₁
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right b1 (pos (-1-δ))
    · calc
        _≤B*((K^2+K)*r^(-2-δ:ℝ)) := mul_le_mul_of_nonneg_left Sq b0.le
        _=(B*(K^2+K))*r^(-2-δ:ℝ) := by ring
        _≤_ := mul_le_mul_of_nonneg_right b2 (pos (-2-δ))

end
end EMClassification
#print axioms EMClassification.norm_actual_original_far_C_ell_D_from_one_raw_phase
