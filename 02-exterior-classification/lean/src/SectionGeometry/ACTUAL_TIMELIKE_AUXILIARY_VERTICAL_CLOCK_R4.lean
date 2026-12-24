import TOD4_CORNER_ACTUAL_ORBIT_SOURCE_ORIENTATION_FROM_TIME_COLUMN_R2
import TOD4_S1_ACTUAL_CAUSAL_CURVE_STRICT_CONORMAL_CROSSING

/-! The cut is smoothed along the true unit-clock timelike normal,
not along the original Killing action. The actual written inverse
gives the vector with dτ(Z)=1 and physical norm eta⁻¹<0. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix MeasureTheory
open scoped Topology
noncomputable section

theorem actualS1_written_temporal_normal_produces_true_unit_clock
    {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℝ) (ℓ : n→ℝ) (D : G.det≠0)
    (T : ℓ ⬝ᵥ (G⁻¹ *ᵥ ℓ)<0) :
    let eta := ℓ ⬝ᵥ (G⁻¹ *ᵥ ℓ)
    let Z := eta⁻¹ • (G⁻¹ *ᵥ ℓ)
    ℓ ⬝ᵥ Z=1 ∧ Z ⬝ᵥ (G *ᵥ Z)=eta⁻¹ ∧ Z ⬝ᵥ (G *ᵥ Z)<0 := by
  dsimp only
  let eta := ℓ ⬝ᵥ (G⁻¹ *ᵥ ℓ)
  let r := G⁻¹ *ᵥ ℓ
  have D' : IsUnit G.det := isUnit_iff_ne_zero.mpr D
  have R : G *ᵥ r=ℓ := by
    unfold r
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ D',Matrix.one_mulVec]
  have U : ℓ ⬝ᵥ (eta⁻¹ • r)=1 := by
    rw [dotProduct_smul,smul_eq_mul]
    change eta⁻¹*eta=1
    exact inv_mul_cancel₀ T.ne
  have E : (eta⁻¹ • r) ⬝ᵥ (G *ᵥ (eta⁻¹ • r))=eta⁻¹ := by
    rw [Matrix.mulVec_smul,R,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,dotProduct_comm r ℓ]
    change eta⁻¹*(eta⁻¹*eta)=eta⁻¹
    rw [inv_mul_cancel₀ T.ne,mul_one]
  exact ⟨U,E,by rw [E,←one_div]; exact div_neg_of_pos_of_neg zero_lt_one T⟩

theorem actualS1_clock_runs_by_the_same_actual_flow_parameter
    (τ : SpaceTimeModel→ℝ) (γ : ℝ→SpaceTimeModel) (Z : SpaceTimeModel→SpaceTimeModel)
    (a b : ℝ) (AB : a≤b)
    (C : ContinuousOn (τ∘γ) (Icc a b))
    (flow : ∀ t∈Ioo a b,HasDerivAt γ (Z (γ t)) t)
    (time : ∀ t∈Ioo a b,∃ L : SpaceTimeModel→L[ℝ] ℝ,
      HasFDerivAt τ L (γ t) ∧ L (Z (γ t))=1) :
    τ (γ b)-τ (γ a)=b-a := by
  have S : ContinuousOn (fun t=>τ (γ t)-t) (Icc a b) := C.sub continuousOn_id
  have D (t : ℝ) (T : t∈Ioo a b) : HasDerivAt (fun t=>τ (γ t)-t) 0 t := by
    obtain ⟨L,H,E⟩ := time t T
    have P : HasDerivAt (fun s : ℝ=>τ (γ s)) (L (Z (γ t))) t :=
      H.comp_hasDerivAt t (flow t T)
    have J : HasDerivAt (fun s : ℝ=>s) (1:ℝ) t := hasDerivAt_id t
    have Z' := P.sub J
    change HasDerivAt (fun s : ℝ=>τ (γ s)-s) (L (Z (γ t))-1) t at Z'
    rw [E,sub_self] at Z'
    exact Z'
  rcases eq_or_lt_of_le AB with E|lt
  · simp [E]
  · obtain ⟨t,T,E⟩ := exists_deriv_eq_slope (fun t=>τ (γ t)-t) lt S
      (fun t T=>(D t T).differentiableAt.differentiableWithinAt)
    rw [(D t T).deriv] at E
    have Q := (div_eq_iff (sub_ne_zero.mpr lt.ne')).mp E.symm
    linarith only [Q]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualS1_written_temporal_normal_produces_true_unit_clock
#print axioms EMClassification.Tod4.actualS1_clock_runs_by_the_same_actual_flow_parameter
