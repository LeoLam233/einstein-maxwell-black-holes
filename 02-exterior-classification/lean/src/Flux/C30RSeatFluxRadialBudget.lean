import _native_ldh_flux_15.C30RSeatFluxPhysicalSign
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford SwitchedFlux PairedGeometry RestHarmonic SpinEnd EMClassification.PairedFlux
open scoped Topology BigOperators Matrix ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
theorem either_signed_true_field_has_an_explicit_radially_integrable_lapse_error
    (S:ActualPairSlot)(E X dL dp db da dj:V3)(L b η H sign:ℝ)
    (hH:1≤H)(sg:|sign|≤1)
    (raw:PhysicalPotGradSmallTiltAt S E X dL dp db da dj L b η H):
    let V:=EStar S E b-(sign/2) • cross3 X S.c
    ∀i:Ix3,|L*V i-dL i|≤100*H*(L*η^2)+4*H*(2*H^2+1)/L:=by
  intro V i
  let u:=L*η^2
  let C:=2*H^2+1
  let D:=(S.n⁻¹ • dp) i
  have lp:0<L:=zero_lt_one.trans_le raw.high
  have np:0<S.n:=lp.trans_le raw.lapse
  have hp:0≤H:=zero_le_one.trans hH
  have u0:0≤u:=mul_nonneg lp.le (sq_nonneg _)
  have a:=physical_potgrad_pays_every_component S E X dp db da dj L b η H sign
    raw.high raw.lapse raw.small.1 raw.small.2 hH sg raw.square raw.shear raw.maxwell raw.shift
    raw.dpBound raw.dbBound raw.daBound raw.djBound raw.realPart raw.imagPart raw.rotation
  have p:|L-S.p|≤9*u+C/L:=a.1
  have n:|L-S.n|≤9*u:=a.2.1
  obtain ⟨bb,aa,jj,xx⟩:=a.2.2 i
  have qb:|D|^2≤H^2:=by simpa only [D,sq_abs] using (actual_outer_sq3_component_le (S.n⁻¹ • dp) i).trans raw.dpBound
  have de:|D|≤H:=le_of_sq_le_sq qb hp
  have en:η^2≤1/4:=by nlinarith only [sq_nonneg (1/2-η),mul_nonneg (sub_nonneg.mpr raw.small.2) (add_nonneg (by norm_num : (0:ℝ)≤1/2) raw.small.1)]
  have rr:S.n/L≤4:=by
    apply (div_le_iff₀ lp).mpr
    have aux:=mul_le_mul_of_nonneg_left en lp.le
    have lh:=le_of_abs_le n
    have rh:= (abs_le.mp n).1
    dsimp only [u] at rh
    linarith only [rh,aux,lp.le]
  have npb:|(L-S.n)+(S.n/L)*(L-S.p)|≤9*u+4*(9*u+C/L):=by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (div_nonneg np.le lp.le)]
    exact add_le_add n (mul_le_mul rr p (abs_nonneg _) (by norm_num))
  have mid:|((L-S.n)+(S.n/L)*(L-S.p))*D|≤(9*u+4*(9*u+C/L))*H:=by
    rw [abs_mul]
    exact mul_le_mul npb de (abs_nonneg _) ((abs_nonneg _).trans npb)
  have identity:L*V i-dL i =
      L*(V i-D)+((L-S.n)+(S.n/L)*(L-S.p))*D-(b/L)*db i-(S.a/L)*da i-(S.j/L)*dj i:=by
    have df:=congrFun raw.differential i
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul] at df
    dsimp only [D,Pi.smul_apply,smul_eq_mul]
    field_simp [lp.ne',np.ne']
    linear_combination -(S.n)*df
  have x0:|L*(V i-D)|≤32*H*u:=xx
  change |(b/L)*db i|≤9*u at bb
  change |(S.a/L)*da i|≤3*H*u at aa
  change |(S.j/L)*dj i|≤3*H*u at jj
  have bound:|L*(V i-D)+((L-S.n)+(S.n/L)*(L-S.p))*D|≤32*H*u+(9*u+4*(9*u+C/L))*H:=
    (abs_add_le _ _).trans (add_le_add x0 mid)
  have sub {x y A B:ℝ}(xx:|x|≤A)(yy:|y|≤B):|x-y|≤A+B:=by
    simpa only [sub_eq_add_neg,abs_neg] using (abs_add_le x (-y)).trans (add_le_add xx (by simpa using yy))
  rw [identity]
  apply (sub (sub (sub bound bb) aa) jj).trans
  have Hu:=mul_le_mul_of_nonneg_right hH u0
  change _≤100*H*u+4*H*C/L
  simp only [div_eq_mul_inv]
  nlinarith only [Hu,u0]

#print axioms either_signed_true_field_has_an_explicit_radially_integrable_lapse_error
end
end EMClassification.Tod3.C30RSeatFlux
