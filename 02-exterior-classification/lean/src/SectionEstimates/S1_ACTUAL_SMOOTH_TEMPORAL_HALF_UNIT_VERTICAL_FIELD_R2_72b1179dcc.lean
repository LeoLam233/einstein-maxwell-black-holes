import TOD4_S1_ACTUAL_TEMPORAL_VERTICAL_TRUE_SMOOTH_ROOM_R5
import TOD4_S1_ACTUAL_TEMPORAL_COMPACT_AUXILIARY_UNIT_STATES

open Set Filter Function Topology
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The actual future observer, divided by the derivative of the
constructed time in that same observer direction, gives a smooth
future unit-clock vertical field. This uses the strict half
margin on actual auxiliary-unit directions; no extra temporal
field, lapse or independent clock is added. -/
theorem actualS1_same_temporal_half_margin_produces_original_future_unit_vertical_field
    (g a : Cov2) (U : Set SpaceTimeModel) (Uo : IsOpen U)
    (τ : SpaceTimeModel→ℝ) (τS : ContDiffOn ℝ ∞ τ U)
    (W : SpaceTimeModel→SpaceTimeModel) (WS : ContDiffOn ℝ ∞ W U)
    (T : ∀ z∈U,chartB g z (W z) (W z)<0)
    (pos : ∀ z∈U,∀ w≠(0:SpaceTimeModel),0<chartB a z w w)
    (margin : ∀ z∈U,∀ u : SpaceTimeModel,
      chartB a z u u=1→chartB g z u u≤0→chartB g z u (W z)≤0→
      (1/2:ℝ)≤fderiv ℝ τ z u) :
    let F := fun z=>(fderiv ℝ τ z (W z))⁻¹ •W z
    ContDiffOn ℝ ∞ F U ∧
      ∀ z∈U,fderiv ℝ τ z (F z)=1∧chartB g z (F z) (F z)<0∧chartB g z (F z) (W z)<0 := by
  intro F
  have sq (G : Cov2) (z w : SpaceTimeModel) (t : ℝ) :
      chartB G z (t•w) (t•w)=t^2*chartB G z w w := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    ring
  have ray (G : Cov2) (z w u : SpaceTimeModel) (t : ℝ) :
      chartB G z (t•w) u=t*chartB G z w u := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
  have P (z : SpaceTimeModel) (Z : z∈U) : 0<fderiv ℝ τ z (W z) := by
    have N : W z≠0 := by
      intro E
      have K := T z Z
      rw [E,map_zero] at K
      exact (lt_irrefl _ K).elim
    let p := chartB a z (W z) (W z)
    have p0 : 0<p := pos z Z (W z) N
    let s := (Real.sqrt p)⁻¹
    have s0 : 0<s := inv_pos.mpr (Real.sqrt_pos.mpr p0)
    have un : chartB a z (s•W z) (s•W z)=1 := by
      rw [sq]
      change (Real.sqrt p)⁻¹^2*p=1
      rw [inv_pow,Real.sq_sqrt p0.le,inv_mul_cancel₀ p0.ne']
    have E := margin z Z (s•W z) un (by rw [sq]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (T z Z).le)
      (by rw [ray]; exact mul_nonpos_of_nonneg_of_nonpos s0.le (T z Z).le)
    rw [map_smul,smul_eq_mul] at E
    exact pos_of_mul_pos_right ((by norm_num : (0:ℝ)<1/2).trans_le E) s0.le
  have D : ContDiffOn ℝ ∞ (fun z=>fderiv ℝ τ z (W z)) U :=
    (τS.fderiv_of_isOpen Uo (m:=∞) (by simp)).clm_apply WS
  refine ⟨(D.inv (fun z Z=>(P z Z).ne')).smul WS,?_⟩
  intro z Z
  let s := (fderiv ℝ τ z (W z))⁻¹
  have s0 : 0<s := inv_pos.mpr (P z Z)
  change fderiv ℝ τ z (s•W z)=1∧chartB g z (s•W z) (s•W z)<0∧chartB g z (s•W z) (W z)<0
  rw [map_smul,smul_eq_mul,show s*fderiv ℝ τ z (W z)=1 from inv_mul_cancel₀ (P z Z).ne',sq,ray]
  exact ⟨rfl,mul_neg_of_pos_of_neg (sq_pos_of_pos s0) (T z Z),mul_neg_of_pos_of_neg s0 (T z Z)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_temporal_half_margin_produces_original_future_unit_vertical_field
