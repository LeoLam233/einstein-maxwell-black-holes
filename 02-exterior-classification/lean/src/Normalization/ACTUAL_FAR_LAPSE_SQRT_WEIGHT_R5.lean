import TOD2_NORM_POSITIVE_LAPSE_TAYLOR_R5
import TOD2_NORM_ACTUAL_NULL_LAPSE_ALIGNED_O2_R4

/-! Positive f from the original null-limit branch. The
Taylor comparison is in the real far Cartesian end, with a
step that is physically in the far region in both directions. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 4400
local notation "E" => SpaceModel
local notation "D" => normActualOrdinaryPartial

private theorem norm_far_lapse_segment_radius
    (x v : E) (s : ℝ) (hv : ‖v‖≤1) (hs : |s|≤‖x‖/2) :
    ‖x‖/2≤‖x+s • v‖ := by
  have A : ‖s • v‖≤‖x‖/2 := (norm_smul s v).le.trans
    ((mul_le_mul_of_nonneg_left hv (norm_nonneg s)).trans (by simpa using hs))
  have B : ‖x‖≤‖x+s • v‖+‖s • v‖ := by
    have h := norm_sub_le (x+s • v) (s • v)
    simpa only [add_sub_cancel_right] using h
  linarith only [A,B]

theorem norm_positive_same_far_lapse_actual_sqrt_weight
    (f : E→ℝ) (A C δ : ℝ) (C0 : 0<C) (δ0 : 0<δ) (v : E) (hv : ‖v‖≤1)
    (base : ∀x:E,A<‖x‖→ContDiffAt ℝ 2 f x ∧ 0<f x ∧ f x≤C*‖x‖^(-δ:ℝ) ∧
      |D (D f v) v x|≤C*‖x‖^(-2-δ:ℝ)) :
    ∃K>0,∀x:E,max 1 (2*A)<‖x‖→
      |D f v x|≤K*‖x‖^(-1-δ/2:ℝ)*Real.sqrt (f x) := by
  let J := C*(2^(2+δ:ℝ)+8)
  have JJ : 0<J := by positivity
  refine ⟨Real.sqrt (2*J),Real.sqrt_pos.mpr (by positivity),?_⟩
  intro x hx
  let r := ‖x‖
  have r0 : 0<r := (zero_lt_one.trans_le (le_max_left 1 (2*A))).trans hx
  have Ar : A<r/2 := by have P := (le_max_right (1:ℝ) (2*A)).trans_lt hx; linarith only [P]
  have atx : ContDiffAt ℝ 2 f x ∧ 0<f x ∧ f x≤C*r^(-δ:ℝ) ∧
      |D (D f v) v x|≤C*r^(-2-δ:ℝ) := base x (Ar.trans_le (by linarith only [r0]))
  let B := J*r^(-2-δ:ℝ)
  have B0 : 0<B := mul_pos JJ (Real.rpow_pos_of_pos r0 _)
  let u := Real.sqrt (2*f x/B)
  have J8 : 8*C≤J := by
    have e : 0≤(2:ℝ)^(2+δ:ℝ) := Real.rpow_nonneg (by norm_num) _
    unfold J
    nlinarith only [mul_nonneg C0.le e]
  have rpow : r^(-2-δ:ℝ)*r^2=r^(-δ:ℝ) := by
    rw [←Real.rpow_natCast r 2,←Real.rpow_add r0]
    congr 1
    norm_num
    ring
  have u2 : u^2=2*f x/B := Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) atx.2.1.le) B0.le)
  have lu : u≤r/2 := by
    apply le_of_sq_le_sq _ (div_nonneg r0.le (by norm_num))
    rw [u2,div_le_iff₀ B0]
    have W := mul_le_mul_of_nonneg_right J8 (Real.rpow_nonneg r0.le (-δ:ℝ))
    have W2 : (r/2)^2 * B=(J*r^(-δ:ℝ))/4 := by
      unfold B
      calc
        _=J*(r^(-2-δ:ℝ)*r^2)/4 := by ring
        _=_ := by rw [rpow]
    rw [W2]
    linarith only [W,atx.2.2.1]
  let g := fun t:ℝ=>x+t • v
  let a := fun t=>f (g t)
  let b := fun t=>D f v (g t)
  let c := fun t=>D (D f v) v (g t)
  have ga (t:ℝ) : HasDerivAt g v t := by
    let V : ℝ→L[ℝ]E := ContinuousLinearMap.toSpanSingleton ℝ v
    have H : HasFDerivAt g V t := V.hasFDerivAt.const_add x
    simpa [V] using H.hasDerivAt
  have cut (t:ℝ) (ht:t∈Icc (-u) u) : A<‖g t‖ :=
    Ar.trans_le (norm_far_lapse_segment_radius x v t hv ((abs_le.mpr ht).trans lu))
  have cr (t:ℝ) (ht:t∈Icc (-u) u) := (base _ (cut _ ht)).1
  have line (q:E→ℝ) (t:ℝ) (dQ : DifferentiableAt ℝ q (g t)) :
      HasDerivAt (q ∘ g) (D q v (g t)) t :=
    dQ.hasFDerivAt.comp_hasDerivAt t (ga t)
  have breg (t:ℝ) (ht:t∈Icc (-u) u) : ContDiffAt ℝ 1 (D f v) (g t) :=
    ((cr t ht).fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const
  have ccont (t:ℝ) (ht:t∈Icc (-u) u) : ContinuousAt (D (D f v) v) (g t) :=
    (((breg t ht).fderiv_right (m:=0) (by decide)).clm_apply contDiffAt_const).continuousAt
  have g0 : g 0=x := by simp [g]
  have a0 : a 0=f x := by rw [show a 0=f (g 0) from rfl,g0]
  have P : |b 0|≤Real.sqrt (2*B*a 0) := by
    apply norm_same_positive_lapse_sqrt_gradient a b c B B0 (a0.symm ▸ atx.2.1)
    rw [a0]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact fun t ht=>((cr t ht).continuousAt.comp (ga t).continuousAt).continuousWithinAt
    · exact fun t ht=>((breg t ht).continuousAt.comp (ga t).continuousAt).continuousWithinAt
    · exact fun t ht=>((ccont t ht).comp (ga t).continuousAt).continuousWithinAt
    · exact fun t ht=>line f t ((cr t ⟨ht.1.le,ht.2.le⟩).differentiableAt (by decide))
    · exact fun t ht=>line (D f v) t ((breg t ⟨ht.1.le,ht.2.le⟩).differentiableAt (by decide))
    · intro t ht
      have R := norm_far_lapse_segment_radius x v t hv ((abs_le.mpr ht).trans lu)
      have pw := Real.rpow_le_rpow_of_nonpos (half_pos r0) R (by linarith only [δ0] : -2-δ≤0)
      have comp : (r/2)^(-2-δ:ℝ)=(2:ℝ)^(2+δ:ℝ)*r^(-2-δ:ℝ) := by
        rw [Real.div_rpow r0.le (by norm_num : (0:ℝ)≤2),div_eq_mul_inv,
          ←Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
        rw [show -(-2-δ)=2+δ by ring,mul_comm]
      change |D (D f v) v (g t)|≤B
      refine ((base _ (cut t ht)).2.2.2.trans (mul_le_mul_of_nonneg_left pw C0.le)).trans ?_
      rw [comp]
      unfold B J
      have extra := mul_nonneg C0.le (Real.rpow_nonneg r0.le (-2-δ:ℝ))
      nlinarith only [extra]
    · exact (base _ (cut u ⟨neg_le_self (Real.sqrt_nonneg _),le_rfl⟩)).2.1.le
    · exact (base _ (cut (-u) ⟨le_rfl,neg_le_self (Real.sqrt_nonneg _)⟩)).2.1.le
  have eq : Real.sqrt (r^(-2-δ:ℝ))=r^(-1-δ/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul r0.le]
    congr 1
    ring
  have out : |D f v x|≤Real.sqrt (2*B*f x) := by simpa only [b,g0,a0] using P
  refine out.trans_eq ?_
  rw [show 2*B*f x=((2*J)*(r^(-2-δ:ℝ)))*f x by unfold B;ring,
    Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) JJ.le) (Real.rpow_nonneg r0.le _)),
    Real.sqrt_mul (mul_nonneg (by norm_num) JJ.le),eq]

end
end EMClassification
#print axioms EMClassification.norm_positive_same_far_lapse_actual_sqrt_weight
