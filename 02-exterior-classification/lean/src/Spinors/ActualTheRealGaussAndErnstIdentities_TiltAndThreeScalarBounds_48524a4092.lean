import integration_tod3.PairedFluxActualStrongOuterMaxwellPrice
import integration_tod3.PairedFluxActualStrongOuterLambdaDifferential

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function SpinClifford SwitchedFlux PairedGeometry EMClassification.PairedFlux
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3700000

theorem actual_spin_the_same_physical_normalized_shift_and_original_Ernst_square_bound_both_unscaled_lapse_deficits
    (S:ActualPairSlot) (X:V3) (Λ b η H:ℝ) (L:1≤Λ) (thin:Λ≤S.n) (ep:0≤η)
    (scalar:Λ^2=S.p^2+b^2+S.a^2+S.j^2-1) (field:sq3 X-S.n^2= -(Λ^2))
    (shift:sq3 (S.n⁻¹ • X)≤η^2) (rot:|b/S.m|≤η) (av:|S.a|≤H) (jv:|S.j|≤H):
    0≤S.p ∧ S.p≤2*Λ ∧ S.m≤3*Λ ∧ S.n≤3*Λ ∧ |b|≤3*Λ*η ∧
      |Λ-S.p|≤9*(Λ*η^2)+(2*H^2+1)/Λ ∧ |Λ-S.n|≤9*(Λ*η^2):=by
  have lp:0<Λ:=by linarith only [L]
  have np:0<S.n:=lp.trans_le thin
  have ab:S.a^2≤H^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg S.a) av 2
  have jb:S.j^2≤H^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg S.j) jv 2
  have p0:0≤S.p:=by nlinarith only [L,thin,S.lapse_compare,S.m_exact,sq_nonneg S.a,sq_nonneg S.j]
  have p2:S.p≤2*Λ:=by
    apply (sq_le_sq₀ p0 (by positivity : 0≤2*Λ)).mp
    nlinarith only [scalar,sq_nonneg S.a,sq_nonneg S.j,sq_nonneg b,show 1≤Λ^2 by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one L 2]
  have m3:S.m≤3*Λ:=by nlinarith only [S.m_exact,p2,L,sq_nonneg S.a,sq_nonneg S.j]
  have n3:S.n≤3*Λ:=S.lapse_compare.trans m3
  have bnd:|b|≤3*Λ*η:=by
    rw [abs_div,abs_of_pos S.m_pos] at rot
    have h:=(div_le_iff₀ S.m_pos).mp rot
    calc _≤η*S.m:=h
         _≤η*(3*Λ):=mul_le_mul_of_nonneg_left m3 ep
         _=_:=by ring
  have b2:b^2≤(3*Λ*η)^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) bnd 2
  have lpprice:|Λ-S.p| *Λ≤(3*Λ*η)^2+(2*H^2+1):=by
    calc
      _≤|Λ-S.p| *(Λ+S.p):=mul_le_mul_of_nonneg_left (le_add_of_nonneg_right p0) (abs_nonneg _)
      _=|b^2+S.a^2+S.j^2-1|:=by rw [←abs_of_nonneg (add_nonneg lp.le p0),←abs_mul];congr 1;nlinarith only [scalar]
      _≤(3*Λ*η)^2+(2*H^2+1):=abs_le.mpr ⟨by nlinarith only [sq_nonneg b,sq_nonneg S.a,sq_nonneg S.j,sq_nonneg H,sq_nonneg (3*Λ*η)],by linarith only [b2,ab,jb]⟩
  have sh:sq3 X≤S.n^2*η^2:=by
    rw [actual_outer_sq3_scale,inv_pow,←div_eq_inv_mul] at shift
    exact (div_le_iff₀ (sq_pos_of_pos np)).mp shift |>.trans_eq (mul_comm _ _)
  have n2:S.n^2≤(3*Λ)^2:=pow_le_pow_left₀ np.le n3 2
  have nprice:(S.n-Λ)*Λ≤(3*Λ)^2*η^2:=by
    calc
      _≤(S.n-Λ)*(S.n+Λ):=mul_le_mul_of_nonneg_left (le_add_of_nonneg_left np.le) (sub_nonneg.mpr thin)
      _=sq3 X:=by nlinarith only [field]
      _≤S.n^2*η^2:=sh
      _≤_:=mul_le_mul_of_nonneg_right n2 (sq_nonneg _)
  refine ⟨p0,p2,m3,n3,bnd,?_,?_⟩
  · apply (le_div_iff₀ lp).mpr lpprice |>.trans_eq
    field_simp;ring
  · rw [abs_of_nonpos (sub_nonpos.mpr thin)]
    apply (le_div_iff₀ lp).mpr (by linarith only [nprice] : -(Λ-S.n)*Λ≤(3*Λ)^2*η^2) |>.trans_eq
    field_simp;ring

#print axioms actual_spin_the_same_physical_normalized_shift_and_original_Ernst_square_bound_both_unscaled_lapse_deficits
end
end EMClassification.Tod3.SpinEnd