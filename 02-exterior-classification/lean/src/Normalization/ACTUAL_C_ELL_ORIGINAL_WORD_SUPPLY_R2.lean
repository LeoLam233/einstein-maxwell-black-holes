import TOD2_NORM_ACTUAL_NULL_PHASE_C_ELL_UNIFORM_R3
import TOD2_NORM_ACTUAL_KILLING_TWO_ORDINARY_PRICE_R2
import TOD2_NORM_ACTUAL_LINEAR_COEFFICIENT_FIRST_PRICE

/-! Consume only the actual raw f,b,h Cartesian jets. Give
the order-one C-J/ell estimates in exactly the same phase,
including the product derivative of the true db in ell. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 4300000
local notation "E" => SpaceModel
local notation "D" => normActualOrdinaryPartial

def normActualNativeEllOfRawWords (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ) (x:E)
    (i:Fin 2) : ℝ :=
  let p := normActualStationaryRawPhaseField f b h x
  ∑j:Ix3,∑k:Ix3,normActualRawPhaseEllRow p i j k*normStationaryActualShiftCurl b x j k

theorem norm_actual_C_ell_all_original_first_word_prices :
    ∃d>0,∃C>0,∀(f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ) (x:E)
      (W₀ W₁ W₂:ℝ),0≤W₀→0≤W₁→0≤W₂→W₀≤d→
      NormWeightedCartesianJet f 0 x W₀ W₁ W₂→
      (∀i:Ix3,NormWeightedCartesianJet (fun y=>b y i) (if i=2 then 1 else 0) x W₀ W₁ W₂)→
      (∀i j:Ix3,NormWeightedCartesianJet (fun y=>h y i j) (if i=j then 1 else 0) x W₀ W₁ W₂)→
      let p := normActualStationaryRawPhaseField f b h
      (∀i j:Fin 2,|normActualRawPhaseC (p x) i j-normPhysicalPlanarQuarterTurn i j|≤C*W₀ ∧
         |normActualRawPhaseC (p x) i j|≤C ∧
         ∀k:Ix3,|D (fun y=>normActualRawPhaseC (p y) i j) (endUnitAxis k) x|≤C*W₁) ∧
      ∀i:Fin 2,|normActualNativeEllOfRawWords f b h x i|≤18*C*W₁ ∧
        ∀k:Ix3,|D (fun y=>normActualNativeEllOfRawWords f b h y i) (endUnitAxis k) x|≤
          18*C*(W₁^2+W₂) := by
  obtain ⟨a,a0,C,c0,H⟩ := norm_actual_C_and_ell_coeff_uniform_on_the_raw_null_phase
  let p₀ := normStationaryRawNullBase
  let S := {p:NormStationaryRawPhase|normStationaryRawSmoothCore p}
  have O : IsOpen S := norm_actual_stationary_raw_smooth_core_isOpen
  have p0 : p₀∈S := norm_original_raw_null_base_in_smooth_core
  obtain ⟨v,v0,hv⟩ := Metric.mem_nhds_iff.mp (O.mem_nhds p0)
  let d := min a (v/2)
  have d0:0<d := lt_min a0 (by positivity)
  refine ⟨d,d0,C,c0,?_⟩
  intro f b h x W₀ W₁ W₂ w0 w1 w2 wd F B G p
  obtain ⟨r,cp,dp⟩ := norm_actual_phase_field_from_original_words f b h x W₀ W₁ W₂ w0 w1 F B G
  have pd : ‖p x-p₀‖≤d := cp.trans wd
  have pa : ‖p x-p₀‖≤a := pd.trans (min_le_left _ _)
  have ps : p x∈S := hv (Metric.mem_ball.mpr (by
    rw [dist_eq_norm]
    exact ((pd.trans (min_le_right _ _))).trans_lt (by linarith only [v0])))
  have each (k:Ix3) := H p x (endUnitAxis k) r pa
  obtain ⟨_,V⟩ := norm_actual_stationary_C_ell_common_raw_smooth_domain
  have reg (i:Fin 2) (j k:Ix3) : DifferentiableAt ℝ (fun y=>normActualRawPhaseEllRow (p y) i j k) x :=
    ((((V i j k) (p x) ps).contDiffAt (O.mem_nhds ps)).differentiableAt (by simp)).comp x r
  have db (j k:Ix3) := norm_actual_shift_curl_first_ordinary_prices b x
    (fun i=>if i=2 then 1 else 0) W₀ W₁ W₂ B j k
  refine ⟨?_,?_⟩
  · intro i j
    refine ⟨((each 0).1 i j).1.trans (mul_le_mul_of_nonneg_left cp c0.le),
      ((each 0).1 i j).2.1,fun k=>?_⟩
    exact ((each k).1 i j).2.2.trans (mul_le_mul_of_nonneg_left (dp k) c0.le)
  · intro i
    let q := fun j:Ix3×Ix3=>fun y:E=>normActualRawPhaseEllRow (p y) i j.1 j.2
    let B' := fun j:Ix3×Ix3=>fun y:E=>normStationaryActualShiftCurl b y j.1 j.2
    have L (k:Ix3) := norm_actual_finite_linear_expression_first_price q B' x (endUnitAxis k)
      C (C*W₁) (2*W₁) (2*W₂) c0.le (mul_nonneg c0.le w1)
      (fun j=>reg i j.1 j.2) (fun j=>(db j.1 j.2).1.differentiableAt (by decide))
      (fun j=>((each k).2 i j.1 j.2).1)
      (fun j=>((each k).2 i j.1 j.2).2.trans (mul_le_mul_of_nonneg_left (dp k) c0.le))
      (fun j=>(db j.1 j.2).2.1) (fun j=>(db j.1 j.2).2.2 k)
    have id : (fun y=>normActualNativeEllOfRawWords f b h y i)=(fun y=>∑j:Ix3×Ix3,q j y*B' j y) := by
      funext y
      rw [Fintype.sum_prod_type]
      rfl
    have card : Fintype.card (Ix3×Ix3)=9 := by decide
    have A := (L 0).2.1
    rw [←id,card,Nat.cast_ofNat] at A
    refine ⟨A.trans_eq (by ring),fun k=>?_⟩
    have J := (L k).2.2
    rw [←id,card,Nat.cast_ofNat] at J
    exact J.trans_eq (by ring)

end
end EMClassification
#print axioms EMClassification.norm_actual_C_ell_all_original_first_word_prices
