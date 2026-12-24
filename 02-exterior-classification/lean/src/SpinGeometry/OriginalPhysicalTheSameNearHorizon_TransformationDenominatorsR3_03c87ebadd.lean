
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The physical near-horizon stationary norm tends to a nonpositive
limit. The original identity between that norm and the same Ernst and
Maxwell potentials therefore keeps all projective denominators uniformly
positive on the actual scaled end, including at the final parameter s=0.
No lapse is used as a denominator. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set
noncomputable section
set_option autoImplicit false

theorem the_original_near_horizon_norm_and_same_Ernst_values_pay_all_four_physical_projective_denominators_for_every_deformation_parameter
    (f fH B K s : ℝ) (U Φ : ℂ)
    (limit : fH≤0) (close : |f-fH|≤1/2) (fb : |f|≤B)
    (Ku : ‖U‖≤K) (Ke : 1≤K) (s₀ : 0≤s) (s₁ : s≤1)
    (original : 2*U.re=1-f+Complex.normSq Φ) :
    let lam := (1-s)/(1+s)
    let q := 1-lam*f
    let χ := U+(s:ℂ)*(1-U)
    let D := Complex.normSq χ
    let L := D/q
    let m := (1+s)^2/(2*L)
    (1/2≤q ∧ q≤1+B) ∧ 1/4≤χ.re ∧
    (1/16≤D ∧ D≤K^2) ∧
    (1/(16*(1+B))≤L ∧ L≤2*K^2) ∧
    (1/(4*K^2)≤m ∧ m≤32*(1+B)) := by
  intro lam q χ D L m
  have Bn : 0≤B := (abs_nonneg f).trans fb
  have Bp : 0<1+B := by linarith
  have Kp : 0<K := zero_lt_one.trans_le Ke
  have Sp : 0<1+s := by linarith
  have lam₀ : 0≤lam := div_nonneg (sub_nonneg.mpr s₁) Sp.le
  have lam₁ : lam≤1 := (div_le_iff₀ Sp).2 (by linarith)
  have F : f≤1/2 := by
    have C := (le_abs_self (f-fH)).trans close
    linarith only [C,limit]
  have fN : -B≤f := by simpa only [neg_neg] using neg_le_neg ((neg_le_abs f).trans fb)
  have ql : 1/2≤q := by
    have low := mul_le_mul_of_nonneg_left F lam₀
    have high := mul_le_mul_of_nonneg_right lam₁ (by norm_num : (0:ℝ)≤1/2)
    change 1/2≤1-lam*f
    linarith only [low,high]
  have qu : q≤1+B := by
    have h := mul_le_mul_of_nonneg_left fN lam₀
    have H := mul_le_mul_of_nonneg_right lam₁ Bn
    change 1-lam*f≤1+B
    linarith only [h,H]
  have qp : 0<q := (by norm_num : (0:ℝ)<1/2).trans_le ql
  have Ur : 1/4≤U.re := by
    have E := Complex.normSq_nonneg Φ
    linarith only [E,original,F]
  have χeq : χ=((1-s:ℝ):ℂ)*U+(s:ℂ) := by
    dsimp only [χ]
    simp only [Complex.ofReal_sub,Complex.ofReal_one]
    ring
  have χr : 1/4≤χ.re := by
    rw [χeq]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have M := mul_le_mul_of_nonneg_left Ur (sub_nonneg.mpr s₁)
    linarith only [M,s₀]
  have χnorm : ‖χ‖≤K := by
    rw [χeq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr s₁),abs_of_nonneg s₀]
    have p := mul_le_mul_of_nonneg_left Ku (sub_nonneg.mpr s₁)
    have q := mul_le_mul_of_nonneg_left Ke s₀
    nlinarith only [p,q]
  have Dl : 1/16≤D := by
    change 1/16≤Complex.normSq χ
    rw [Complex.normSq_apply]
    nlinarith only [mul_nonneg (sub_nonneg.mpr χr) (by linarith : 0≤χ.re+1/4),sq_nonneg χ.im]
  have Du : D≤K^2 := by
    change Complex.normSq χ≤K^2
    rw [Complex.normSq_eq_norm_sq]
    exact (sq_le_sq₀ (norm_nonneg _) Kp.le).2 χnorm
  have Dp : 0<D := (by norm_num : (0:ℝ)<1/16).trans_le Dl
  have Lp : 0<L := div_pos Dp qp
  have Ll : 1/(16*(1+B))≤L := by
    change 1/(16*(1+B))≤D/q
    apply (div_le_div_iff₀ (mul_pos (by norm_num) Bp) qp).2
    have A := mul_le_mul_of_nonneg_right Dl (mul_nonneg (by norm_num) Bp.le : 0≤16*(1+B))
    nlinarith only [A,qu]
  have Lu : L≤2*K^2 := by
    apply (div_le_iff₀ qp).2
    have A := mul_le_mul_of_nonneg_left ql (mul_nonneg (by norm_num) (sq_nonneg K) : 0≤2*K^2)
    nlinarith only [Du,A]
  have mL : 1/(4*K^2)≤m := by
    change 1/(4*K^2)≤(1+s)^2/(2*L)
    apply (div_le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos Kp)) (mul_pos (by norm_num) Lp)).2
    have H : 1≤(1+s)^2 := by nlinarith only [s₀,sq_nonneg s]
    have H' := mul_le_mul_of_nonneg_right H (mul_nonneg (by norm_num) (sq_nonneg K) : 0≤4*K^2)
    nlinarith only [Lu,H']
  have mU : m≤32*(1+B) := by
    change (1+s)^2/(2*L)≤32*(1+B)
    apply (div_le_iff₀ (mul_pos (by norm_num) Lp)).2
    have S₀ : (1+s)^2≤(2:ℝ)^2 :=
      (sq_le_sq₀ Sp.le (by norm_num : 0≤(2:ℝ))).2 (by linarith only [s₁])
    have S : (1+s)^2≤4 := by norm_num at S₀; exact S₀
    have H := (div_le_iff₀ (mul_pos (by norm_num : 0<(16:ℝ)) Bp)).1 Ll
    nlinarith only [S,H]
  exact ⟨⟨ql,qu⟩,χr,⟨Dl,Du⟩,⟨Ll,Lu⟩,⟨mL,mU⟩⟩

theorem the_same_original_scaled_norm_and_complex_Ernst_remainders_supply_all_uniform_denominator_margins_before_using_any_final_graph_renewal
    {X : Type*} (W : Set X) (f : ℝ→X→ℝ) (U Φ : ℝ→X→ℂ) (fH : X→ℝ) (UH : X→ℂ)
    (B C : ℝ) (B₀ : 0≤B) (C₀ : 0≤C)
    (trueLimit : ∀x∈W,fH x≤0 ∧ |fH x|≤B ∧ ‖UH x‖≤B)
    (close : ∀ε∈Ioo (0:ℝ) 1,∀x∈W,|f ε x-fH x|≤C*ε ∧ ‖U ε x-UH x‖≤C*ε)
    (original : ∀ε∈Ioo (0:ℝ) 1,∀x∈W,2*(U ε x).re=1-f ε x+Complex.normSq (Φ ε x)) :
    ∃η>0,∀ ε∈Ioo (0:ℝ) η,∀x∈W,∀s∈Icc (0:ℝ) 1,
      let lam := (1-s)/(1+s)
      let q := 1-lam*f ε x
      let χ := U ε x+(s:ℂ)*(1-U ε x)
      let D := Complex.normSq χ
      let L := D/q
      let m := (1+s)^2/(2*L)
      (1/2≤q ∧ q≤2+B) ∧ 1/4≤χ.re ∧
      (1/16≤D ∧ D≤(B+1)^2) ∧
      (1/(16*(2+B))≤L ∧ L≤2*(B+1)^2) ∧
      (1/(4*(B+1)^2)≤m ∧ m≤32*(2+B)) := by
  let η := min 1 (1/(2*(C+1)))
  have cp : 0<C+1 := by linarith
  have ep : 0<1/(2*(C+1)) := one_div_pos.mpr (mul_pos (by norm_num) cp)
  refine ⟨η,lt_min zero_lt_one ep,?_⟩
  intro ε hε x hx s hs
  have ε₁ : ε∈Ioo (0:ℝ) 1 := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have εC : ε≤1/(2*(C+1)) := hε.2.le.trans (min_le_right _ _)
  have E := (le_div_iff₀ (mul_pos (by norm_num) cp)).1 εC
  have near : C*ε≤1/2 := by nlinarith only [E,hε.1.le]
  obtain ⟨f₁,u₁⟩ := close ε ε₁ x hx
  obtain ⟨fm,fb,ub⟩ := trueLimit x hx
  have fB : |f ε x|≤B+1 := by
    calc
      _=|(f ε x-fH x)+fH x| := by rw [sub_add_cancel]
      _≤|f ε x-fH x|+|fH x| := abs_add_le _ _
      _≤_ := by linarith only [f₁,fb,near]
  have uB : ‖U ε x‖≤B+1 := by
    calc
      _=‖(U ε x-UH x)+UH x‖ := by rw [sub_add_cancel]
      _≤‖U ε x-UH x‖+‖UH x‖ := norm_add_le _ _
      _≤_ := by linarith only [u₁,ub,near]
  simpa only [show 1+(B+1)=2+B by ring] using
    the_original_near_horizon_norm_and_same_Ernst_values_pay_all_four_physical_projective_denominators_for_every_deformation_parameter
      (f ε x) (fH x) (B+1) (B+1) s (U ε x) (Φ ε x) fm (f₁.trans near) fB uB
      (by linarith only [B₀]) hs.1 hs.2 (original ε ε₁ x hx)
end
end EMClassification.Tod3.C30RSeatFlux

#print axioms EMClassification.Tod3.C30RSeatFlux.the_original_near_horizon_norm_and_same_Ernst_values_pay_all_four_physical_projective_denominators_for_every_deformation_parameter
#print axioms EMClassification.Tod3.C30RSeatFlux.the_same_original_scaled_norm_and_complex_Ernst_remainders_supply_all_uniform_denominator_margins_before_using_any_final_graph_renewal
