import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_FINITE_SLOT_SMOOTH_COEFFICIENT_PURE_WORDS_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The compact factor includes the Ernst parameter. The constants do not change as
this parameter varies. The differentiated mixed entry retains its single logarithm. -/
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem every_nonempty_derivative_of_a_smooth_compact_AF_coefficient_keeps_the_extra_inverse_radius_uniformly_in_its_frozen_parameter
    {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G:V→F) (O K:Set V) (oo:IsOpen O) (kc:IsCompact K) (ko:K⊆O)
    (gc:ContDiffOn ℝ ∞ G O) (n:ℕ) (np:0<n) :
    ∃ C>0,∀(P:E→V) (U:Set E) (x:E) (r A:ℝ),IsOpen U→x∈U→P x∈K→
      MapsTo P U O→ContDiffOn ℝ ∞ P U→1≤r→0≤A→
      (∀j,1≤j→j≤n→‖iteratedFDeriv ℝ j P x‖≤A^j/r^(j+1))→
      ‖iteratedFDeriv ℝ n (G∘P) x‖≤C*A^n/r^(n+1) := by
  obtain ⟨C,C0,comp⟩:=actualOuter_native_compact_composition_pays_pointwise_radial_powers
    (E:=E) G O K oo kc ko gc n
  refine ⟨n.factorial*C,by positivity,?_⟩
  intro P U x r A uo xu pk mo sc r1 A0 hd
  let b:=r^((n:ℝ)⁻¹)
  have r0:0<r:=zero_lt_one.trans_le r1
  have nn:(n:ℝ)≠0:=by exact_mod_cast np.ne'
  have b1:1≤b:=Real.one_le_rpow r1 (inv_nonneg.mpr (Nat.cast_nonneg n))
  have b0:0<b:=zero_lt_one.trans_le b1
  have bn:b^n=r:=by
    change (r^((n:ℝ)⁻¹))^n=r
    rw [←Real.rpow_natCast,←Real.rpow_mul r0.le,inv_mul_cancel₀ nn,Real.rpow_one]
  have jet (j:ℕ) (pos:1≤j) (jn:j≤n) : ‖iteratedFDeriv ℝ j P x‖≤(A/(r*b))^j := by
    apply (hd j pos jn).trans
    rw [div_pow,mul_pow,pow_succ]
    exact div_le_div_of_nonneg_left (pow_nonneg A0 j) (mul_pos (pow_pos r0 _) (pow_pos b0 _))
      (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ b1 jn).trans_eq bn) (pow_nonneg r0.le j))
  have h:=comp P U x (A/(r*b)) uo xu pk mo sc jet
  apply h.trans_eq
  rw [div_pow,mul_pow,bn,pow_succ,mul_div_assoc]

/-- A prefactor of order zero multiplying the true (t,i) row cannot cost its
additional radial power or its single log. This is the all-order local product,
not a bound on a cutoff assembled later. -/
theorem the_uniform_physical_AF_product_rule_preserves_the_true_weight_of_both_factors_on_their_actual_open_room
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U:Set E) (uo:IsOpen U) (x:E) (hx:x∈U) (f g:E→ℝ)
    (cf:ContDiffOn ℝ ∞ f U) (cg:ContDiffOn ℝ ∞ g U)
    (n k l:ℕ) (r A B w v:ℝ) (rp:0<r)
    (fr:∀j, j≤n→‖iteratedFDeriv ℝ j f x‖≤A*w/r^(j+k))
    (gr:∀j, j≤n→‖iteratedFDeriv ℝ j g x‖≤B*v/r^(j+l)) :
    ‖iteratedFDeriv ℝ n (fun z=>f z*g z) x‖≤
      ((∑ i∈Finset.range (n+1),(n.choose i:ℝ))*(A*B))*(w*v)/r^(n+(k+l)) := by
  have eq (h:E→ℝ) (hs:ContDiffOn ℝ ∞ h U) (i:ℕ) : iteratedFDerivWithin ℝ i h U x=iteratedFDeriv ℝ i h x :=
    iteratedFDerivWithin_eq_iteratedFDeriv uo.uniqueDiffOn
      ((hs.contDiffAt (uo.mem_nhds hx)).of_le (by simp)) hx
  have b:=norm_iteratedFDerivWithin_mul_le (𝕜:=ℝ) cf cg uo.uniqueDiffOn hx (n:=n) (by simp)
  rw [eq _ (cf.mul cg)] at b
  apply b.trans
  calc
    _ ≤ ∑ i∈Finset.range (n+1),(n.choose i:ℝ)*((A*B)*(w*v)/r^(n+(k+l))) := by
      apply Finset.sum_le_sum
      intro i hi
      have h: i≤n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [eq _ cf,eq _ cg,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have c:=mul_le_mul (fr i h) (gr (n-i) (Nat.sub_le ..)) (norm_nonneg _)
        ((norm_nonneg _).trans (fr i h))
      apply c.trans_eq
      rw [div_mul_div_comm,←pow_add,show i+k+(n-i+l)=n+(k+l) by omega];ring
    _ = _ := by rw [←Finset.sum_mul];ring

#print axioms every_nonempty_derivative_of_a_smooth_compact_AF_coefficient_keeps_the_extra_inverse_radius_uniformly_in_its_frozen_parameter
#print axioms the_uniform_physical_AF_product_rule_preserves_the_true_weight_of_both_factors_on_their_actual_open_room
end
end EMClassification.C30RSeatEnds
