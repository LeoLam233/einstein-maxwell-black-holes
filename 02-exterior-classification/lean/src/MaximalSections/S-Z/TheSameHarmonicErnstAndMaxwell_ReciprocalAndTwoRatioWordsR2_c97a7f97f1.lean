import C30RTod5TheOriginalOuterWeightedFieldsKeepTheirOwnDerivativeAndPureCoefficientUnderTrueRadiusRestrictionsR2
import C30RTod5TheOriginalLinearHarmonicRadiusRemovesOneWeightedOrderWithoutChangingItsLogarithmicWeightR2

namespace EMClassification.Tod4
open Set Filter Function Metric
open Tod3.RestHarmonic Tod3.PairedGeometry
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "E" => SpaceModel
local notation "SS" => C30RTod5TrueWeightedScalar

private theorem timesRadiusCentered (S:ℝ)(S1:1≤S)(m:ℝ)(f:E→ℝ)
    (h:SS S 2 1 (fun x=>f x-restActualPureMonopole m x)):
    SS S 1 1 (fun x=>‖x‖*f x-m):=by
  refine (c30rTod5_multiplying_by_the_same_true_original_harmonic_radius_removes_exactly_one_weighted_grade S1 h).congr ?_
  intro x hx
  have r:0<‖x‖:=zero_lt_one.trans (S1.trans_lt hx)
  change ‖x‖*(f x-m*(‖x‖)⁻¹)=‖x‖*f x-m
  field_simp [r.ne'] <;> ring

private theorem pureAfterCenter {S:ℝ}{f:E→ℝ}{m:ℝ}(h:SS S 1 1 (fun x=>f x-m)):
    SS S 0 0 f:=
  (h.trade.add (C30RTod5TrueWeightedScalar.const S m)).congr (fun x _=>sub_add_cancel _ _)

private theorem mulCenter {R:ℝ}{f g:E→ℝ}{a b:ℝ}
    (f1:SS R 1 1 (fun x=>f x-a))(g1:SS R 1 1 (fun x=>g x-b)):
    SS R 1 1 (fun x=>f x*g x-a*b):=
  ((f1.mul (pureAfterCenter g1)).add (g1.scale a)).congr (fun x _=>by ring)

theorem c30rTod5_the_same_true_mass_monopole_and_complex_charge_pay_the_literal_reciprocal_potential_and_both_native_Maxwell_ratios
    (U Φ:E→ℂ)(S M Ce Cm:ℝ)(S1:1≤S)(Mp:0<M)
    (Ur:SS S 2 1 (fun x=>(U x).re-restActualPureMonopole M x))
    (Ui:SS S 2 1 (fun x=>(U x).im))
    (Fr:SS S 2 1 (fun x=>(Φ x).re-restActualPureMonopole Ce x))
    (Fi:SS S 2 1 (fun x=>(Φ x).im-restActualPureMonopole Cm x)):
    let P:=fun x=>((U x)⁻¹-1).re
    let b:=fun x=> -((U x)⁻¹-1).im
    let p:=fun x=>(Φ x/U x).re
    let j:=fun x=>(Φ x/U x).im
    ∃ R≥S,1≤R ∧ (∀x:E,R<‖x‖→U x≠0) ∧
      SS R 1 1 (fun x=>P x/‖x‖-M⁻¹) ∧ SS R 0 1 b ∧
      SS R 1 1 (fun x=>p x-Ce/M) ∧ SS R 1 1 (fun x=>j x-Cm/M):=by
  intro P b p j
  let A:=fun x=>‖x‖*(U x).re
  let B:=fun x=>‖x‖*(U x).im
  let C:=fun x=>‖x‖*(Φ x).re
  let D:=fun x=>‖x‖*(Φ x).im
  let ν:=fun x=>A x*A x+B x*B x
  have A1:SS S 1 1 (fun x=>A x-M):=timesRadiusCentered S S1 M _ Ur
  have B1:SS S 1 1 B:=c30rTod5_multiplying_by_the_same_true_original_harmonic_radius_removes_exactly_one_weighted_grade S1 Ui
  have C1:SS S 1 1 (fun x=>C x-Ce):=timesRadiusCentered S S1 Ce _ Fr
  have D1:SS S 1 1 (fun x=>D x-Cm):=timesRadiusCentered S S1 Cm _ Fi
  have A0:=pureAfterCenter A1
  have N0:SS S 0 0 ν:=(A0.mul A0).add (B1.trade.mul B1.trade)
  obtain ⟨Ra,RaS,ra⟩:=A1.tailSmall (M/2) (half_pos Mp)
  obtain ⟨Rn,RnS,Bn,Bn0,rb⟩:=N0.tailBound
  let R:=max Ra Rn
  have RS:S≤R:=((le_max_left _ _).trans RaS).trans (le_max_left _ _)
  have R1:1≤R:=S1.trans RS
  have box(x:E)(hx:R<‖x‖):(M/2)^2≤ν x ∧ ν x≤Bn:=by
    have ha:=abs_lt.mp (ra x ((le_max_left _ _).trans_lt hx))
    have hh:M/2≤A x:=by linarith only [ha.1]
    have qa:=pow_le_pow_left₀ (half_pos Mp).le hh 2
    refine ⟨?_,(le_abs_self _).trans (rb x ((le_max_right _ _).trans_lt hx))⟩
    change (M/2)^2≤A x*A x+B x*B x
    calc
      _≤A x^2:=qa
      _≤_:=by rw [pow_two];exact le_add_of_nonneg_right (mul_self_nonneg (B x))
  have νs:SS R 0 0 (fun x=>(ν x)⁻¹):=(N0.restrict RS).inv R1 _ _ (sq_pos_of_pos (half_pos Mp)) Bn0 box
  have νp(x:E)(hx:R<‖x‖):0<ν x:=(sq_pos_of_pos (half_pos Mp)).trans_le (box x hx).1
  have normSq(x:E):ν x=‖x‖^2*Complex.normSq (U x):=by
    dsimp only [ν,A,B]
    rw [Complex.normSq_apply]
    ring
  have un(x:E)(hx:R<‖x‖):U x≠0:=by
    intro h
    have n:=normSq x
    rw [h,Complex.normSq_zero,mul_zero] at n
    exact (νp x hx).ne' n
  let ar:=fun x=>A x*(ν x)⁻¹
  let bi:=fun x=>B x*(ν x)⁻¹
  have A1r:=A1.restrict RS
  have B1r:=B1.restrict RS
  have B1b:SS R 1 1 (fun x=>bi x-0):=by
    simpa only [bi,sub_zero,add_zero] using B1r.mul νs
  have delta:SS R 1 1 (fun x=>ar x-M⁻¹):=by
    have n₁:SS R 1 1 (fun x=> (A x-M)*A x+B x*B x):=
      (A1r.mul (A0.restrict RS)).add ((B1r.mul B1r).trade)
    have b:=((n₁.mul νs).scale (-M⁻¹))
    refine b.congr (fun x hx=>?_ )
    have expand:(A x-M)*A x+B x*B x=ν x-M*A x:=by dsimp only [ν];ring
    change -M⁻¹*(((A x-M)*A x+B x*B x)*(ν x)⁻¹)=A x*(ν x)⁻¹-M⁻¹
    rw [expand]
    field_simp [Mp.ne',(νp x hx).ne'] <;> ring
  have q:=c30rTod5_the_true_unit_reciprocal_harmonic_radius_has_its_full_pure_first_graded_order R R1
  have p₂:SS R 1 1 (fun x=>P x/‖x‖-M⁻¹):=by
    refine (delta.sub (q.weaken (by decide : 1≤1) (by decide : 0≤1))).congr (fun x hx=>?_ )
    have rp:0<‖x‖:=zero_lt_one.trans (R1.trans_lt hx)
    have dn:Complex.normSq (U x)≠0:=(Complex.normSq_pos.mpr (un x hx)).ne'
    simp only [P,ar,A,Complex.sub_re,Complex.one_re,Complex.inv_re,normSq]
    field_simp [rp.ne',dn] <;> ring
  have b₁:SS R 0 1 b:=by
    have bb:=c30rTod5_multiplying_by_the_same_true_original_harmonic_radius_removes_exactly_one_weighted_grade R1
      (show SS R 1 1 bi by simpa only [sub_zero] using B1b)
    refine bb.congr (fun x hx=>?_ )
    have rp:0<‖x‖:=zero_lt_one.trans (R1.trans_lt hx)
    have dn:Complex.normSq (U x)≠0:=(Complex.normSq_pos.mpr (un x hx)).ne'
    simp only [bi,B,b,Complex.sub_im,Complex.one_im,Complex.inv_im,sub_zero,normSq]
    field_simp [rp.ne',dn] <;> ring
  have p₁:SS R 1 1 (fun x=>p x-Ce/M):=by
    refine ((mulCenter (C1.restrict RS) delta).add (mulCenter (D1.restrict RS) B1b)).congr (fun x hx=>?_ )
    have rp:0<‖x‖:=zero_lt_one.trans (R1.trans_lt hx)
    have dn:Complex.normSq (U x)≠0:=(Complex.normSq_pos.mpr (un x hx)).ne'
    simp only [p,C,D,ar,bi,A,B,Complex.div_re,normSq]
    field_simp [rp.ne',dn,Mp.ne'] <;> ring
  have j₁:SS R 1 1 (fun x=>j x-Cm/M):=by
    refine ((mulCenter (D1.restrict RS) delta).sub (mulCenter (C1.restrict RS) B1b)).congr (fun x hx=>?_ )
    have rp:0<‖x‖:=zero_lt_one.trans (R1.trans_lt hx)
    have dn:Complex.normSq (U x)≠0:=(Complex.normSq_pos.mpr (un x hx)).ne'
    simp only [j,C,D,ar,bi,A,B,Complex.div_im,normSq]
    field_simp [rp.ne',dn,Mp.ne'] <;> ring
  exact ⟨R,RS,R1,un,p₂,b₁,p₁,j₁⟩

#print axioms c30rTod5_the_same_true_mass_monopole_and_complex_charge_pay_the_literal_reciprocal_potential_and_both_native_Maxwell_ratios
end
end EMClassification.Tod4
