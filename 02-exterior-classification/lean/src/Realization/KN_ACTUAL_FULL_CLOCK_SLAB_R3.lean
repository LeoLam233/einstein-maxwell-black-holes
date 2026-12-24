import TOD2_REALIZATION_KN_ACTUAL_AXIAL_COMPACT_SPEED_R6
import TOD2_REALIZATION_MP_ACTUAL_TRUE_CLOCK_DERIVATIVE_BUDGET_R4
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! One original BL clock window for the same real KN exterior, with
all angular slots taken on the actual sphere (no polar division). -/
namespace EMClassification.KNConverse
open Set Filter Function
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

local notation "S" => (Fin 3→ℝ)

theorem kn_actual_causal_clock_speed_without_reparametrization
    (P:Parameters) (r s dr:ℝ) (n v:S) (h:actualSphereSquare n=1) (hr:outer P<r)
    (s0:0<s) (C:actualKNAmbientSphereSquare P r s dr n v≤0) :
    |dr|≤s ∧ |dr|/(r-outer P)≤(1/P.M)*s ∧ ‖v‖≤(3/P.M)*s := by
  let w:=fun i=>v i/s
  have E : s^2*actualKNAmbientSphereSquare P r 1 (dr/s) n w =
      actualKNAmbientSphereSquare P r s dr n v := by
    unfold actualKNAmbientSphereSquare actualSphereSquare smoothAzimuthSphereForm w
    field_simp [s0.ne']
  have D : actualKNAmbientSphereSquare P r 1 (dr/s) n w≤0 :=
    nonpos_of_mul_nonpos_right (E.symm ▸ C) (sq_pos_of_pos s0)
  obtain ⟨A,B,V⟩ := kn_true_shift_and_actual_ordinary_velocity_bounds P r (dr/s) n w h hr D
  rw [abs_div,abs_of_pos s0] at A B
  refine ⟨by simpa only [one_mul] using (div_le_iff₀ s0).mp A,?_ ,?_⟩
  · rw [div_div, mul_comm s,←div_div] at B
    exact (div_le_iff₀ s0).mp B
  · have W : w=s⁻¹ • v := by funext i; change v i/s=s⁻¹*v i; ring
    rw [W,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s0),←div_eq_inv_mul] at V
    exact (div_le_iff₀ s0).mp V

theorem kn_actual_full_clock_slab_positive_radial_gap
    (P:Parameters) (r dr T t:ℝ→ℝ) (n v:ℝ→S) (a b:ℝ)
    (R:ContinuousOn r (Icc a b)) (TC:ContinuousOn T (Icc a b))
    (N:ContinuousOn n (Icc a b))
    (RD:∀x∈Ioo a b,HasDerivAt r (dr x) x)
    (TD:∀x∈Ioo a b,HasDerivAt T (t x) x)
    (ND:∀x∈Ioo a b,HasDerivAt n (v x) x)
    (Tpos:∀x∈Ioo a b,0<t x)
    (Sphere:∀x∈Icc a b,actualSphereSquare (n x)=1)
    (Far:∀x∈Icc a b,outer P<r x)
    (C:∀x∈Ioo a b,actualKNAmbientSphereSquare P (r x) (t x) (dr x) (n x) (v x)≤0)
    (aB:a≤b) :
    let B:=T b-T a
    0≤B ∧ ∀x∈Icc a b,
      outer P+(r a-outer P)*Real.exp (-((1/P.M)*B))≤r x ∧
      r x≤r a+B ∧ ‖n x-n a‖≤(3/P.M)*B := by
  intro B
  have A : a∈Icc a b:=⟨le_rfl,aB⟩
  have Z : b∈Icc a b:=⟨aB,le_rfl⟩
  have M : MonotoneOn T (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) TC
    · rw [interior_Icc]
      exact fun x X=>(TD x X).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x X
      rw [(TD x X).deriv]
      exact (Tpos x X).le
  refine ⟨sub_nonneg.mpr (M A Z aB),?_⟩
  intro x X
  have cap : T x-T a≤B:=sub_le_sub_right (M X Z X.2) _
  have J : Icc a x⊆Icc a b:=fun y Y=>⟨Y.1,Y.2.trans X.2⟩
  have K : Ioo a x⊆Ioo a b:=fun y Y=>⟨Y.1,Y.2.trans_le X.2⟩
  have V (y:ℝ) (Y:y∈Ioo a x) := kn_actual_causal_clock_speed_without_reparametrization P
    (r y) (t y) (dr y) (n y) (v y) (Sphere y (J ⟨Y.1.le,Y.2.le⟩))
      (Far y (J ⟨Y.1.le,Y.2.le⟩)) (Tpos y (K Y)) (C y (K Y))
  have U := norm_MP_actual_scalar_clock_derivative_budget r T dr t a x 1 (R.mono J) (TC.mono J)
    (fun y Y=>RD y (K Y)) (fun y Y=>TD y (K Y)) (fun y Y=>by simpa only [one_mul] using (V y Y).1) X.1
  have upper : r x≤r a+B := by linarith only [(abs_le.mp U).2,cap]
  have left (y:ℝ) (Y:y∈Icc a x) : 0<r y-outer P:=sub_pos.mpr (Far y (J Y))
  let g:=fun y=>Real.log (r y-outer P)
  have G : ContinuousOn g (Icc a x) := ((R.mono J).sub continuousOn_const).log
    (fun y Y=>(left y Y).ne')
  have GD (y:ℝ) (Y:y∈Ioo a x) :
      HasDerivAt g (dr y/(r y-outer P)) y := ((RD y (K Y)).sub_const _).log (left y ⟨Y.1.le,Y.2.le⟩).ne'
  have W (y:ℝ) (Y:y∈Ioo a x) : |dr y/(r y-outer P)|≤(1/P.M)*t y := by
    rw [abs_div,abs_of_pos (left y ⟨Y.1.le,Y.2.le⟩)]
    exact (V y Y).2.1
  have GW := norm_MP_actual_scalar_clock_derivative_budget g T (fun y=>dr y/(r y-outer P)) t a x
    (1/P.M) G (TC.mono J) GD (fun y Y=>TD y (K Y)) W X.1
  have gL : g a-(1/P.M)*B≤g x := by
    have E := mul_le_mul_of_nonneg_left cap (one_div_nonneg.mpr P.mass_pos.le)
    linarith only [(abs_le.mp GW).1,E]
  have Gexp := Real.exp_le_exp.mpr gL
  change Real.exp (Real.log (r a-outer P)-(1/P.M)*B)≤Real.exp (Real.log (r x-outer P)) at Gexp
  rw [Real.exp_sub,Real.exp_log (sub_pos.mpr (Far a A)),Real.exp_log (sub_pos.mpr (Far x X)),
    div_eq_mul_inv,←Real.exp_neg] at Gexp
  have l : outer P+(r a-outer P)*Real.exp (-((1/P.M)*B))≤r x := by linarith only [Gexp]
  let c:=3/P.M
  have c0 : 0<c:=div_pos (by norm_num) P.mass_pos
  have cN (y:ℝ) (Y:y∈Ioo a x) : HasDerivAt (fun z=>c⁻¹ • n z) (c⁻¹ • v y) y := by
    change HasDerivAt (c⁻¹ • n) (c⁻¹ • v y) y
    exact (ND y (K Y)).const_smul c⁻¹
  have speed (y:ℝ) (Y:y∈Ioo a x) : ‖c⁻¹ • v y‖≤t y := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr c0)]
    have Bc : ‖v y‖≤c*t y := (V y Y).2.2
    simpa only [←mul_assoc,inv_mul_cancel₀ c0.ne',one_mul] using
      mul_le_mul_of_nonneg_left Bc (inv_nonneg.mpr c0.le)
  have Cn : ContinuousOn (fun z=>c⁻¹ • n z) (Icc a x) := by
    change ContinuousOn ((fun _:ℝ=>c⁻¹) • n) (Icc a x)
    exact continuousOn_const.smul (N.mono J)
  have Q := norm_MP_actual_spatial_clock_derivative_budget (fun z=>c⁻¹ • n z) (fun z=>c⁻¹ • v z) T t a x
    Cn (TC.mono J) cN (fun y Y=>TD y (K Y)) speed X.1
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr c0),←div_eq_inv_mul] at Q
  exact ⟨l,upper,((div_le_iff₀ c0).mp Q).trans (by simpa only [mul_comm] using (mul_le_mul_of_nonneg_left cap c0.le))⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_causal_clock_speed_without_reparametrization
#print axioms EMClassification.KNConverse.kn_actual_full_clock_slab_positive_radial_gap
