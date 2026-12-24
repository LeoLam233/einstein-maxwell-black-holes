import TOD2_NORM_RADIAL_KILLING_BOUND_R2
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A uniform two-chord comparison on the original end. Chords
stay in the same annulus; their derivatives have the same pointwise
radial bound. This implements the common-limit step without an
arbitrary normalization of the true angular basis. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 4200000

theorem norm_acute_same_radius_chord {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (R : ℝ) (_hr : 0<R) (hx : ‖x‖=R) (hy : ‖y‖=R)
    (ac : 0 ≤ inner ℝ x y) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    R/2≤‖(1-s) • x+s • y‖ := by
  have c : inner ℝ y x=inner ℝ x y := real_inner_comm x y
  have q : ‖(1-s) • x+s • y‖^2 =
      ((1-s)^2+s^2)*R^2+2*(1-s)*s*inner ℝ x y := by
    rw [←real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right]
    simp only [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,hx,hy,c]
    rw [abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1]
    ring
  have k : (1/2:ℝ)≤(1-s)^2+s^2 := by nlinarith only [sq_nonneg (2*s-1)]
  have m := mul_le_mul_of_nonneg_right k (sq_nonneg R)
  have p := mul_nonneg (mul_nonneg (by linarith only [hs.2] : 0≤2*(1-s)) hs.1) ac
  have h : (R/2)^2≤‖(1-s) • x+s • y‖^2 := by nlinarith only [q,m,p,sq_nonneg R]
  exact le_of_sq_le_sq h (norm_nonneg _)

theorem norm_orthogonal_length_on_real_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x a b : E) (hn : x≠0) (ha : a≠0) (hb : b≠0) (ab : inner ℝ a b=0) :
    ∃w:E,‖w‖=‖x‖ ∧ inner ℝ x w=0 := by
  let p (v : E) := v-(inner ℝ x v/‖x‖^2) • x
  have r : 0<‖x‖ := norm_pos_iff.mpr hn
  have t (v : E) : inner ℝ x (p v)=0 := by
    unfold p
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
    ring
  have ne : ∃v:E,p v≠0 := by
    by_contra! hz
    have A : a=(inner ℝ x a/‖x‖^2) • x := sub_eq_zero.mp (hz a)
    have B : b=(inner ℝ x b/‖x‖^2) • x := sub_eq_zero.mp (hz b)
    have A₀ : inner ℝ x a/‖x‖^2≠0 := by
      intro q; exact ha (A.trans (by rw [q,zero_smul]))
    have B₀ : inner ℝ x b/‖x‖^2≠0 := by
      intro q; exact hb (B.trans (by rw [q,zero_smul]))
    have C : 0=(inner ℝ x a/‖x‖^2)*(inner ℝ x b/‖x‖^2)*‖x‖^2 := by
      calc
        _ = inner ℝ a b := ab.symm
        _ = inner ℝ ((inner ℝ x a/‖x‖^2) • x) ((inner ℝ x b/‖x‖^2) • x) := congrArg₂ (inner ℝ) A B
        _ = _ := by rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq];ring
    exact (mul_ne_zero (mul_ne_zero A₀ B₀) (pow_ne_zero 2 r.ne')) C.symm
  obtain ⟨v,v₀⟩ := ne
  let s := ‖x‖/‖p v‖
  refine ⟨s • p v,?_,?_⟩
  · have hp := norm_pos_iff.mpr v₀
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos r hp)]
    exact div_mul_cancel₀ _ hp.ne'
  · rw [real_inner_smul_right,t v,mul_zero]

theorem norm_same_radius_two_acute_chords {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y a b : E) (nx : x≠0) (ha : a≠0) (hb : b≠0) (ab : inner ℝ a b=0) :
    ∃w:E,‖w‖=‖x‖ ∧ 0 ≤ inner ℝ x w ∧ 0 ≤ inner ℝ w y := by
  obtain ⟨v,hv,hx⟩ := norm_orthogonal_length_on_real_sphere x a b nx ha hb ab
  by_cases q : 0 ≤ inner ℝ v y
  · exact ⟨v,hv,hx.ge,q⟩
  · refine ⟨-v,by simpa only [norm_neg],by rw [inner_neg_right,hx,neg_zero],?_⟩
    rw [inner_neg_left]
    exact neg_nonneg.mpr (le_of_not_ge q)

theorem norm_true_end_common_sphere_comparison {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (V : E→Y) (x y a b : E) (R C : ℝ) (r : 0<R) (hC : 0≤C)
    (hx : ‖x‖=R) (hy : ‖y‖=R) (ha : a≠0) (hb : b≠0) (ab : inner ℝ a b=0)
    (H : ∀p:E,R/2≤‖p‖→ContDiffAt ℝ 1 V p ∧ ‖fderiv ℝ V p‖≤C) :
    ‖V x-V y‖≤4*R*C := by
  have nx : x≠0 := norm_pos_iff.mp (hx.symm ▸ r)
  obtain ⟨w,hw₀,xw,wy⟩ := norm_same_radius_two_acute_chords x y a b nx ha hb ab
  have hw : ‖w‖=R := hw₀.trans hx
  have one (v z : E) (hv : ‖v‖=R) (hz : ‖z‖=R) (ac : 0 ≤ inner ℝ v z) :
      ‖V z-V v‖≤2*R*C := by
    let p := fun s:ℝ=>(1-s) • v+s • z
    have h (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ContDiffAt ℝ 1 V (p s) ∧ ‖fderiv ℝ V (p s)‖≤C :=
      H _ (norm_acute_same_radius_chord v z R r hv hz ac s hs)
    have D (s : ℝ) : HasDerivAt p (z-v) s := by
      have e := (((hasDerivAt_id' s).const_sub (1:ℝ)).smul_const v).add
        ((hasDerivAt_id' s).smul_const z)
      have q : HasDerivAt p ((-1:ℝ) • v+(1:ℝ) • z) s := e
      rw [neg_one_smul,one_smul,add_comm,←sub_eq_add_neg] at q
      exact q
    let A := fun s=>fderiv ℝ V (p s) (z-v)
    have c₁ : ContinuousOn (V∘p) (Icc (0:ℝ) 1) := fun s hs=>
      ((h s hs).1.continuousAt.comp (D s).continuousAt).continuousWithinAt
    have c₂ : ContinuousOn A (Icc (0:ℝ) 1) := fun s hs=>
      ((((h s hs).1.fderiv_right (m:=0) (by simp)).continuousAt.comp
        (D s).continuousAt).clm_apply continuousAt_const).continuousWithinAt
    have price (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ‖A s‖≤2*R*C := by
      have bound : ‖z-v‖≤2*R := by
        have d := norm_sub_le z v
        rw [hz,hv] at d
        linarith only [d]
      exact ((fderiv ℝ V (p s)).le_opNorm (z-v)).trans
        ((mul_le_mul (h s hs).2 bound (norm_nonneg _) hC).trans_eq (mul_comm _ _))
    have q := norm_original_radial_fundamental_bound (V∘p) A (fun _=>2*R*C)
      zero_le_one c₁ c₂ continuousOn_const
      (fun s hs=>((h s ⟨hs.1.le,hs.2.le⟩).1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (D s))
      price
    simpa [p,Function.comp_apply,intervalIntegral.integral_const] using q
  have a₁ := one x w hx hw xw
  have a₂ := one w y hw hy wy
  rw [←norm_neg (V w-V x),neg_sub] at a₁
  rw [←norm_neg (V y-V w),neg_sub] at a₂
  have P := norm_add_le (V x-V w) (V w-V y)
  rw [show V x-V w+(V w-V y)=V x-V y by abel] at P
  linarith only [P,a₁,a₂]

end
end EMClassification
#print axioms EMClassification.norm_acute_same_radius_chord
#print axioms EMClassification.norm_orthogonal_length_on_real_sphere
#print axioms EMClassification.norm_true_end_common_sphere_comparison

