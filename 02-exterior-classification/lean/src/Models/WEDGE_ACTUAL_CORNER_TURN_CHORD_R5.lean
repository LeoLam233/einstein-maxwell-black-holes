import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic

/-! C30R §4, the actual local corner exclusion. The two
spatial tangent directions have a strict chord-length deficit
and each points into the same selected local wedge. The
deficit survives the true o(t) displacement and weak graph
Lipschitz error. -/
namespace EMClassification.WedgeTurn
open Set
open scoped RealInnerProductSpace
noncomputable section
set_option autoImplicit false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem original_distinct_unit_gradients_short_inward_chord
    (u v:E) (hu:‖u‖=1) (hv:‖v‖=1) (ne:u≠v) :
    let d := ‖u-v‖^2/2
    0<d ∧ 0<2-‖u+v‖ ∧ inner ℝ (u-v) u=d ∧ inner ℝ (u-v) (-v)=d := by
  intro d
  have dp : 0<‖u-v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have p₁ := real_inner_self_eq_norm_sq (u+v)
  have p₂ := real_inner_self_eq_norm_sq (u-v)
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq,hu,hv] at p₁ p₂
  have c : inner ℝ u v=inner ℝ v u := real_inner_comm _ _
  have sh : ‖u+v‖<2 := by
    by_contra! n
    nlinarith only [p₁,p₂,sq_pos_of_pos dp,mul_nonneg (sub_nonneg.mpr n) (show 0≤‖u+v‖+2 by positivity)]
  refine ⟨by unfold d;positivity,sub_pos.mpr sh,?_ ,?_⟩
  · rw [inner_sub_left,real_inner_self_eq_norm_sq,hu]
    unfold d
    nlinarith only [p₂,c]
  · rw [inner_neg_right,inner_sub_left,real_inner_self_eq_norm_sq,hv]
    unfold d
    nlinarith only [p₂,c]

theorem original_actual_wedge_chord_is_inside_and_short
    (u v:E) (hu:‖u‖=1) (hv:‖v‖=1) (ne:u≠v) :
    ∃η>0,∀(t:ℝ),0<t→∀(p q:E),
      ‖p-t • u‖≤η*t→‖q-t • (-v)‖≤η*t→
      ∀(wedge:E→ℝ),
      (∀x:E,‖x‖≤2*t→|wedge x-inner ℝ (u-v) x|≤η*‖x‖)→
      (∀s∈Icc (0:ℝ) 1,0<wedge ((1-s) • p+s • q)) ∧
      (1+η)*‖p-q‖<2*t := by
  obtain ⟨d0,g0,i₁,i₂⟩ := original_distinct_unit_gradients_short_inward_chord u v hu hv ne
  let d := ‖u-v‖^2/2
  let g := 2-‖u+v‖
  let n := u-v
  let η := min (1/2) (min (d/(4*(‖n‖+2))) (g/8))
  have dp : 0<d := d0
  have gp : 0<g := g0
  have η0 : 0<η := by unfold η;positivity
  have η₁ : η≤1/2 := min_le_left _ _
  have ηd : η≤d/(4*(‖n‖+2)) := (min_le_right _ _).trans (min_le_left _ _)
  have ηg : η≤g/8 := (min_le_right _ _).trans (min_le_right _ _)
  have ηD : η*(‖n‖+2)≤d/4 := by
    have h := (le_div_iff₀ (by positivity : 0<4*(‖n‖+2))).mp ηd
    nlinarith only [h]
  refine ⟨η,η0,?_⟩
  intro t t0 p q ep eq wedge approximation
  have p0 : ‖p‖≤(1+η)*t := by
    calc
      ‖p‖=‖(p-t • u)+t • u‖ := by rw [sub_add_cancel]
      _≤‖p-t • u‖+‖t • u‖ := norm_add_le _ _
      _≤η*t+t := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos t0,hu,mul_one];exact add_le_add ep le_rfl
      _=_ := by ring
  have q0 : ‖q‖≤(1+η)*t := by
    calc
      ‖q‖=‖(q-t • (-v))+t • (-v)‖ := by rw [sub_add_cancel]
      _≤‖q-t • (-v)‖+‖t • (-v)‖ := norm_add_le _ _
      _≤η*t+t := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos t0,norm_neg,hv,mul_one];exact add_le_add eq le_rfl
      _=_ := by ring
  have I₁ : inner ℝ n u=d := i₁
  have I₂ : inner ℝ n (-v)=d := i₂
  have pin : (d-η*‖n‖)*t ≤ inner ℝ n p := by
    have h := (abs_real_inner_le_norm n (p-t • u)).trans (mul_le_mul_of_nonneg_left ep (norm_nonneg n))
    rw [inner_sub_right,real_inner_smul_right,I₁] at h
    nlinarith only [(abs_le.mp h).1]
  have qin : (d-η*‖n‖)*t ≤ inner ℝ n q := by
    have h := (abs_real_inner_le_norm n (q-t • (-v))).trans (mul_le_mul_of_nonneg_left eq (norm_nonneg n))
    rw [inner_sub_right,real_inner_smul_right,I₂] at h
    nlinarith only [(abs_le.mp h).1]
  constructor
  · intro s hs
    let x : E := (1-s) • p+s • q
    have s0 : 0≤s := hs.1
    have s1 : 0≤1-s := sub_nonneg.mpr hs.2
    have cap : ‖x‖≤2*t := calc
      _≤‖(1-s) • p‖+‖s • q‖ := norm_add_le _ _
      _=(1-s)*‖p‖+s*‖q‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg s0,abs_of_nonneg s1]
      _≤(1-s)*((1+η)*t)+s*((1+η)*t) := add_le_add (mul_le_mul_of_nonneg_left p0 s1) (mul_le_mul_of_nonneg_left q0 s0)
      _=(1+η)*t := by ring
      _≤_ := mul_le_mul_of_nonneg_right (by linarith only [η₁]) t0.le
    have innerBound : (d-η*‖n‖)*t ≤ inner ℝ n x := by
      unfold x
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
      have h := add_le_add (mul_le_mul_of_nonneg_left pin s1) (mul_le_mul_of_nonneg_left qin s0)
      convert h using 1; ring
    have a := (abs_le.mp (approximation x cap)).1
    have b := mul_le_mul_of_nonneg_left cap η0.le
    have h := mul_le_mul_of_nonneg_right ηD t0.le
    have dt := mul_pos dp t0
    change 0<wedge x
    nlinarith only [a,b,h,dt,innerBound]
  · have split : p-q=(p-t • u)-(q-t • (-v))+t • (u+v) := by
      rw [smul_add,smul_neg]
      abel
    have len : ‖p-q‖≤(‖u+v‖+2*η)*t := by
      rw [split]
      calc
        _≤‖(p-t • u)-(q-t • (-v))‖+‖t • (u+v)‖ := norm_add_le _ _
        _≤(‖p-t • u‖+‖q-t • (-v)‖)+‖t • (u+v)‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
        _≤(η*t+η*t)+t*‖u+v‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos t0];exact add_le_add (add_le_add ep eq) le_rfl
        _=_ := by ring
    have ηp : η^2≤η/2 := by
      have h := mul_le_mul_of_nonneg_left η₁ η0.le
      nlinarith only [h]
    have gp' : ‖u+v‖≤2 := sub_nonneg.mp gp.le
    have mul₁ : η*‖u+v‖≤2*η := by
      have h := mul_le_mul_of_nonneg_left gp' η0.le
      nlinarith only [h]
    have sh : (1+η)*(‖u+v‖+2*η)<2 := by
      unfold g at ηg gp
      nlinarith only [ηg,gp,ηp,mul₁]
    calc
      _≤(1+η)*((‖u+v‖+2*η)*t) := mul_le_mul_of_nonneg_left len (by positivity)
      _=((1+η)*(‖u+v‖+2*η))*t := by ring
      _<_ := mul_lt_mul_of_pos_right sh t0

theorem original_wedge_no_turn_from_actual_short_chord
    (t η s p q:ℝ) (t0:0<t) (len:(1+η)*s<2*t)
    (up:p=t) (low:q= -t) (weak:|p-q|≤(1+η)*s) : False := by
  rw [up,low] at weak
  rw [abs_of_pos (by linarith only [t0] : 0<t- -t)] at weak
  linarith only [weak,len]

end
end EMClassification.WedgeTurn
#print axioms EMClassification.WedgeTurn.original_distinct_unit_gradients_short_inward_chord
#print axioms EMClassification.WedgeTurn.original_actual_wedge_chord_is_inside_and_short
#print axioms EMClassification.WedgeTurn.original_wedge_no_turn_from_actual_short_chord
