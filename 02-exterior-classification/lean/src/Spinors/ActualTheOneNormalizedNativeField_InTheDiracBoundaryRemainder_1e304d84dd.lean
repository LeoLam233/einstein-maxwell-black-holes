import integration_tod3.SpinActualTheRealGaussAndErnstIdentitiesForceBothUnscaledLapseDeficitsFromTheOriginalSmallTiltAndThreeScalarBounds

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function SpinClifford SwitchedFlux PairedGeometry EMClassification.PairedFlux
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7200000

theorem actual_spin_each_native_component_is_paid_by_the_same_normalized_Euclidean_frame_square
    (d:V3) (N q:ℝ) (np:0<N) (qp:0≤q) (v:sq3 (N⁻¹ • d)≤q^2) (i:Ix3):|d i|≤N*q:=by
  have g:((N⁻¹ • d) i)^2≤q^2:=(actual_outer_sq3_component_le _ i).trans v
  have h:|(N⁻¹ • d) i|≤q:=(sq_le_sq₀ (abs_nonneg _) qp).mp (by simpa only [sq_abs] using g)
  change |N⁻¹*d i|≤q at h
  rw [abs_mul,abs_of_pos (inv_pos.mpr np),←div_eq_inv_mul] at h
  exact ((div_le_iff₀ np).mp h).trans_eq (mul_comm _ _)

theorem actual_spin_the_real_signed_normalized_Maxwell_rows_pay_every_term_in_the_unscaled_lapse_differential
    (S:ActualPairSlot) (E X dp db da dj:V3) (Λ b η H sign:ℝ) (lp:1≤Λ) (ln:Λ≤S.n)
    (η₀:0≤η) (η₁:η≤1/2) (H₀:1≤H) (sg:|sign|≤1)
    (scalar:Λ^2=S.p^2+b^2+S.a^2+S.j^2-1) (clock:sq3 X-S.n^2= -(Λ^2))
    (rows:dp=S.n • E-cross3 X S.magnetic ∧ db=(-S.n) • S.magnetic-cross3 X E ∧
      da=S.n • S.E₁-cross3 X S.B₁ ∧ dj=(-S.n) • S.B₁-cross3 X S.E₁)
    (Xb:sq3 (S.n⁻¹ • X)≤η^2) (pbound:sq3 (S.n⁻¹ • dp)≤H^2) (bbound:sq3 (S.n⁻¹ • db)≤η^2)
    (abound:sq3 (S.n⁻¹ • da)≤η^4) (jbound:sq3 (S.n⁻¹ • dj)≤η^4)
    (av:|S.a|≤H) (jv:|S.j|≤H) (br:|b/S.m|≤η):
    let V:=EStar S E b-(sign/2) • cross3 X S.c
    |Λ-S.p|≤9*(Λ*η^2)+(2*H^2+1)/Λ ∧ |Λ-S.n|≤9*(Λ*η^2) ∧
    ∀i:Ix3,|((b/Λ) • db) i|≤9*(Λ*η^2) ∧ |((S.a/Λ) • da) i|≤3*H*(Λ*η^2) ∧
      |((S.j/Λ) • dj) i|≤3*H*(Λ*η^2) ∧ |(Λ • (V-S.n⁻¹ • dp)) i|≤32*H*(Λ*η^2):=by
  intro V
  obtain ⟨_,_,_,n3,b3,Lp,Ln⟩:=actual_spin_the_same_physical_normalized_shift_and_original_Ernst_square_bound_both_unscaled_lapse_deficits S X Λ b η H lp ln η₀ scalar clock Xb br av jv
  have L0:0<Λ:=by linarith only [lp]
  have np:0<S.n:=L0.trans_le ln
  have hp:0≤H:=by linarith only [H₀]
  have nL:S.n/Λ≤3:=(div_le_iff₀ L0).mpr (by linarith only [n3])
  have aJ (v:ℝ) (D:V3) (bnd:|v|≤H) (raw:sq3 (S.n⁻¹ • D)≤η^4) (i:Ix3):|((v/Λ) • D) i|≤3*H*(Λ*η^2):=by
    have dt:=actual_spin_each_native_component_is_paid_by_the_same_normalized_Euclidean_frame_square D S.n (η^2) np (sq_nonneg _) (raw.trans_eq (by ring)) i
    change |(v/Λ)*D i|≤_
    rw [abs_mul,abs_div,abs_of_pos L0]
    calc
      _≤(H/Λ)*(S.n*η^2):=mul_le_mul (div_le_div_of_nonneg_right bnd L0.le) dt (abs_nonneg _) (div_nonneg hp L0.le)
      _=(S.n/Λ)*(H*η^2):=by ring
      _≤3*(H*η^2):=mul_le_mul_of_nonneg_right nL (mul_nonneg hp (sq_nonneg _))
      _≤_:=by nlinarith only [mul_nonneg (mul_nonneg hp (sq_nonneg η)) (sub_nonneg.mpr lp)]
  have D:=actual_outer_true_signed_E_error_same_Maxwell_price S E X dp db da dj b η H η₀ η₁ H₀ np rows Xb pbound bbound abound jbound av jv br sign sg
  refine ⟨Lp,Ln,fun i=>⟨?_,aJ _ _ av abound i,aJ _ _ jv jbound i,?_⟩⟩
  · change |(b/Λ)*db i|≤_
    rw [abs_mul,abs_div,abs_of_pos L0]
    have bb:|b|/Λ≤3*η:=(div_le_iff₀ L0).mpr (b3.trans_eq (by ring))
    have dd:=actual_spin_each_native_component_is_paid_by_the_same_normalized_Euclidean_frame_square db S.n η np η₀ bbound i
    calc
      _≤(3*η)*((3*Λ)*η):=mul_le_mul bb (dd.trans (mul_le_mul_of_nonneg_right n3 η₀)) (abs_nonneg _) (by positivity)
      _=_:=by ring
  · have sl:= (actual_outer_sq3_component_le (V-S.n⁻¹ • dp) i).trans D
    have eq:|(V-S.n⁻¹ • dp) i|≤32*H*η^2:=by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤32*H*η^2)).mp
      rw [sq_abs]
      exact sl.trans (by nlinarith only [mul_nonneg (sq_nonneg H) (sq_nonneg (η^2))])
    change |Λ*(V-S.n⁻¹ • dp) i|≤_
    rw [abs_mul,abs_of_pos L0]
    exact (mul_le_mul_of_nonneg_left eq L0.le).trans_eq (by ring)

#print axioms actual_spin_the_real_signed_normalized_Maxwell_rows_pay_every_term_in_the_unscaled_lapse_differential
end
end EMClassification.Tod3.SpinEnd
