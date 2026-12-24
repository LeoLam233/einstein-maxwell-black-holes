import C30RTod5TheOriginalOuterWeightedFieldsKeepTheirOwnDerivativeAndPureCoefficientUnderTrueRadiusRestrictionsR2
import C30RTod5TheOriginalLinearHarmonicRadiusRemovesOneWeightedOrderWithoutChangingItsLogarithmicWeightR2

namespace EMClassification.Tod4
open Set Filter Function Metric
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.PairedGeometry
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "E" => SpaceModel
local notation "SS" => C30RTod5TrueWeightedScalar

private theorem centerPure {S:ℝ}{f:E→ℝ}{c:ℝ}(q:SS S 1 1 (fun x=>f x-c)):SS S 0 0 f:=
  (q.trade.add (C30RTod5TrueWeightedScalar.const S c)).congr (fun x _=>sub_add_cancel _ _)

theorem c30rTod5_the_same_optical_lapse_and_its_exact_original_two_ratio_squares_preserve_the_mass_and_lapse_defects_at_every_order
    (L P b a j:E→ℝ)(R M a₀ j₀:ℝ)(R1:1≤R)(Mp:0<M)
    (Ll:SS R 0 0 (fun x=>L x/‖x‖))
    (Pr:SS R 1 1 (fun x=>P x/‖x‖-M⁻¹))(b0:SS R 0 1 b)
    (a1:SS R 1 1 (fun x=>a x-a₀))(j1:SS R 1 1 (fun x=>j x-j₀))
    (physical:∀x:E,R<‖x‖→0<L x ∧ (L x)^2=P x^2+b x^2+a x^2+j x^2-1):
    let m:=fun x=>P x+1-(a x^2+j x^2)/2
    ∃ T≥R,1≤T ∧ (∀x:E,T<‖x‖→0<m x) ∧
      SS T 0 0 (fun x=>(m x/‖x‖)⁻¹) ∧ SS T 0 0 a ∧ SS T 0 0 j ∧
      SS T 1 1 (fun x=>b x/m x) ∧ SS T 1 2 (fun x=>L x-P x):=by
  intro m
  let A:=fun x=>P x/‖x‖
  let H:=fun x=>a x^2+j x^2
  let s:=fun x=>L x/‖x‖+A x
  let mR:=fun x=>m x/‖x‖
  let E₀:=fun x=>1-(1/2:ℝ)*H x
  let q:=fun x:E=>(‖x‖)⁻¹
  let C:=fun x=>b x^2+H x-1
  have m0:0<M⁻¹:=inv_pos.mpr Mp
  have q1:SS R 1 0 q:=c30rTod5_the_true_unit_reciprocal_harmonic_radius_has_its_full_pure_first_graded_order R R1
  have A0:SS R 0 0 A:=centerPure Pr
  have a0:SS R 0 0 a:=centerPure a1
  have j0:SS R 0 0 j:=centerPure j1
  have h0:SS R 0 0 H:=by simpa only [H,pow_two] using (a0.mul a0).add (j0.mul j0)
  have e0:SS R 0 0 E₀:=(C30RTod5TrueWeightedScalar.const R 1).sub (h0.scale (1/2))
  have mm(x:E)(hx:R<‖x‖):mR x=A x+q x*E₀ x:=by
    have rx:0<‖x‖:=zero_lt_one.trans (R1.trans_lt hx)
    dsimp only [mR,m,A,q,E₀]
    field_simp [rx.ne'] <;> ring
  have mr:SS R 1 1 (fun x=>mR x-M⁻¹):=
    (Pr.add ((q1.mul e0).weaken (by decide : 1≤1) (by decide : 0≤1))).congr (fun x hx=>by
      change P x/‖x‖-M⁻¹+q x*E₀ x=mR x-M⁻¹
      rw [mm x hx]
      change A x-M⁻¹+q x*E₀ x=A x+q x*E₀ x-M⁻¹
      ring)
  have mPure:SS R 0 0 mR:=centerPure mr
  have s0:SS R 0 0 s:=Ll.add A0
  obtain ⟨Ta,TaR,aa⟩:=Pr.tailSmall (M⁻¹/2) (half_pos m0)
  obtain ⟨Tm,TmR,am⟩:=mr.tailSmall (M⁻¹/2) (half_pos m0)
  obtain ⟨Ts,TsR,B,B0,bs⟩:=s0.tailBound
  obtain ⟨Tn,TnR,D,D0,bn⟩:=mPure.tailBound
  let T:=max (max Ta Tm) (max Ts Tn)
  have tA:Ta≤T:=(le_max_left _ _).trans (le_max_left _ _)
  have tM:Tm≤T:=(le_max_right _ _).trans (le_max_left _ _)
  have tS:Ts≤T:=(le_max_left _ _).trans (le_max_right _ _)
  have tN:Tn≤T:=(le_max_right _ _).trans (le_max_right _ _)
  have tr:R≤T:=((le_max_left _ _).trans TaR).trans tA
  have T1:1≤T:=R1.trans tr
  have rp (x:E)(hx:T<‖x‖):0<‖x‖:=zero_lt_one.trans (T1.trans_lt hx)
  have boxes(x:E)(hx:T<‖x‖):(M⁻¹/2≤s x ∧ s x≤B) ∧ (M⁻¹/2≤mR x ∧ mR x≤D):=by
    have ha:=abs_lt.mp (aa x (tA.trans_lt hx))
    have hm:=abs_lt.mp (am x (tM.trans_lt hx))
    have lp:=div_pos (physical x (tr.trans_lt hx)).1 (rp x hx)
    exact ⟨⟨by dsimp only [s,A];linarith only [ha.1,lp],(le_abs_self _).trans (bs x (tS.trans_lt hx))⟩,
      ⟨by linarith only [hm.1],(le_abs_self _).trans (bn x (tN.trans_lt hx))⟩⟩
  have mp(x:E)(hx:T<‖x‖):0<m x:=by
    simpa only [zero_mul] using (lt_div_iff₀ (rp x hx)).1 ((half_pos m0).trans_le (boxes x hx).2.1)
  have si:SS T 0 0 (fun x=>(s x)⁻¹):=(s0.restrict tr).inv T1 _ _ (half_pos m0) B0
    (fun x hx=>(boxes x hx).1)
  have mi:SS T 0 0 (fun x=>(mR x)⁻¹):=(mPure.restrict tr).inv T1 _ _ (half_pos m0) D0
    (fun x hx=>(boxes x hx).2)
  have bM:SS T 1 1 (fun x=>b x/m x):=by
    have raw:=((q1.restrict tr).mul mi).mul (b0.restrict tr)
    refine raw.congr (fun x hx=>?_ )
    dsimp only [q,mR]
    field_simp [(rp x hx).ne',(mp x hx).ne'] <;> ring
  have C2:SS R 0 2 C:=by
    have hb:SS R 0 2 (fun x=>b x^2):=by simpa only [pow_two] using b0.mul b0
    exact (hb.add (h0.weaken (by decide : 0≤0) (by decide : 0≤2))).sub
      ((C30RTod5TrueWeightedScalar.const R 1).weaken (by decide : 0≤0) (by decide : 0≤2))
  have defect:SS T 1 2 (fun x=>L x-P x):=by
    have raw:=((q1.restrict tr).mul si).mul (C2.restrict tr)
    refine raw.congr (fun x hx=>?_ )
    have hp:0<L x+P x:=by
      have xS:0<s x:=(half_pos m0).trans_le (boxes x hx).1.1
      have se:s x=(L x+P x)/‖x‖:=by dsimp only [s,A];ring
      rw [se] at xS
      simpa only [zero_mul] using (lt_div_iff₀ (rp x hx)).1 xS
    have eq:C x=(L x-P x)*(L x+P x):=by
      dsimp only [C,H]
      nlinarith only [(physical x (tr.trans_lt hx)).2]
    have se:s x=(L x+P x)/‖x‖:=by dsimp only [s,A];ring
    change (‖x‖)⁻¹*(s x)⁻¹*C x=L x-P x
    rw [se,eq]
    field_simp [(rp x hx).ne',hp.ne'] <;> ring
  exact ⟨T,tr,T1,mp,mi,a0.restrict tr,j0.restrict tr,bM,defect⟩

#print axioms c30rTod5_the_same_optical_lapse_and_its_exact_original_two_ratio_squares_preserve_the_mass_and_lapse_defects_at_every_order
end
end EMClassification.Tod4
