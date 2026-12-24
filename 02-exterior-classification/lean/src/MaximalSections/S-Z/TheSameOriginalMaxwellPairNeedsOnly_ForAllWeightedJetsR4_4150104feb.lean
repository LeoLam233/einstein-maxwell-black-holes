import C30RTod5OriginalThreeComponentMaxwellPricesCloseUnderTheirLiteralWeightedProductsAndCrossesR2

namespace EMClassification.Tod4
open Set Filter Function Metric
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
local notation "E" => SpaceModel
local notation "SV" => C30RTod5TrueWeightedVector
local notation "SS" => C30RTod5TrueWeightedScalar

theorem c30rTod5_the_same_original_two_physical_Maxwell_rows_solve_their_actual_electric_error_by_one_true_scalar_inverse
    (Y P Q e b:V3)(p:P=e-cross3 Y b)(q:Q=b+cross3 Y e)(pos:0<1-sq3 Y):
    e-P=(1/(1-sq3 Y)) •
      (cross3 Y Q-(dot3 Y P) • Y+(sq3 Y) • P) ∧ b=Q-cross3 Y e:=by
  have vector:(1-sq3 Y) • (e-P)=cross3 Y Q-(dot3 Y P) • Y+(sq3 Y) • P:=by
    rw [p,q]
    let L:V3:=(1-sq3 Y) • (e-(e-cross3 Y b))
    let R:V3:=cross3 Y (b+cross3 Y e)-(dot3 Y (e-cross3 Y b)) • Y+(sq3 Y) • (e-cross3 Y b)
    change L=R
    have c₀ (u v:V3):(cross3 u v) 0=u 1*v 2-u 2*v 1:=rfl
    have c₁ (u v:V3):(cross3 u v) 1=u 2*v 0-u 0*v 2:=rfl
    have c₂ (u v:V3):(cross3 u v) 2=u 0*v 1-u 1*v 0:=rfl
    have h₀:L 0=R 0:=by simp only [L,R,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,c₀,c₁,c₂,sq3,dot3];ring
    have h₁:L 1=R 1:=by simp only [L,R,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,c₀,c₁,c₂,sq3,dot3];ring
    have h₂:L 2=R 2:=by simp only [L,R,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,c₀,c₁,c₂,sq3,dot3];ring
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  have vi:=(congrArg (fun a:V3=>(1/(1-sq3 Y)) • a) vector)
  change (1/(1-sq3 Y)) • ((1-sq3 Y) • (e-P))=
    (1/(1-sq3 Y)) • (cross3 Y Q-(dot3 Y P) • Y+(sq3 Y) • P) at vi
  have scalar:(1/(1-sq3 Y))*(1-sq3 Y)=1:=one_div_mul_cancel pos.ne'
  rw [smul_smul,scalar,one_smul] at vi
  exact ⟨vi,by rw [q,add_sub_cancel_right]⟩

theorem c30rTod5_a_true_subunit_Maxwell_pair_has_the_weighted_original_electric_error_and_magnetic_slot_at_all_orders
    (Y P Q e b:E→V3)(S:ℝ)(S1:1≤S)
    (YS:SV S 1 1 Y)(PS:SV S 0 0 P)(QS:SV S 1 1 Q)
    (sample:∀x:E,S<‖x‖→P x=e x-cross3 (Y x) (b x) ∧ Q x=b x+cross3 (Y x) (e x))
    (subunit:∀x:E,S<‖x‖→(1/2:ℝ)≤1-sq3 (Y x)):
    SV S 2 2 (fun x=>e x-P x) ∧ SV S 0 0 e ∧ SV S 1 1 b:=by
  let O:=restActualExteriorOpen S
  let sq:=fun x=>sq3 (Y x)
  let D:=fun x=>1-sq x
  let H:=fun x=>1/D x
  have sq22:SS S 2 2 sq:=C30RTod5TrueWeightedVector.dot YS YS
  have D0:SS S 0 0 D:=(C30RTod5TrueWeightedScalar.const S 1).sub sq22.trade.trade
  have Dbox(x:E)(hx:S<‖x‖):(1/2:ℝ)≤D x ∧ D x≤1:=⟨subunit x hx,sub_le_self _ (norm_sq3_nonneg _)⟩
  obtain ⟨Hsm,Hrate⟩:=c30rTod5_every_same_real_optical_background_smooth_read_keeps_its_pure_zero_order_from_its_fixed_compact_values
    D (fun t=>1/t) S (1/2) 1 S1 (by norm_num) (by norm_num) D0.1
    (by rw [←show c30rTod5OriginalPowerLogWeight 0=actualOuterPureWeight from
      funext (fun x=>pow_zero (actualOuterLogWeight x))];exact D0.2) Dbox
    (contDiffOn_const.div contDiffOn_id (fun t ht=>(show 0<t from ht).ne'))
  have H0:SS S 0 0 H:=by
    refine ⟨Hsm,?_⟩
    rw [show c30rTod5OriginalPowerLogWeight 0=actualOuterPureWeight from
      funext (fun x=>pow_zero (actualOuterLogWeight x))]
    exact Hrate
  have a:SV S 2 2 (fun x=>cross3 (Y x) (Q x)):=YS.cross QS
  have dot:SS S 1 1 (fun x=>dot3 (Y x) (P x)):=YS.dot PS
  have b₁:SV S 2 2 (fun x=>(dot3 (Y x) (P x)) • Y x):=C30RTod5TrueWeightedVector.smul dot YS
  have b₂:SV S 2 2 (fun x=>sq x • P x):=C30RTod5TrueWeightedVector.smul sq22 PS
  have sum:=C30RTod5TrueWeightedVector.smul H0 ((a.sub b₁).add b₂)
  have read(x:E)(hx:x∈O):e x-P x=H x •
      (cross3 (Y x) (Q x)-(dot3 (Y x) (P x)) • Y x+(sq x) • P x) ∧
      b x=Q x-cross3 (Y x) (e x):=
    c30rTod5_the_same_original_two_physical_Maxwell_rows_solve_their_actual_electric_error_by_one_true_scalar_inverse
      (Y x) (P x) (Q x) (e x) (b x) (sample x hx).1 (sample x hx).2
      ((by norm_num:(0:ℝ)<1/2).trans_le (subunit x hx))
  have ep:SV S 2 2 (fun x=>e x-P x):=by
    intro i
    exact (sum i).congr (fun x hx=>(congrArg (fun v:V3=>v i) (read x hx).1).symm)
  have e0:SV S 0 0 e:=by
    intro i
    exact (((ep i).trade.trade).add (PS i)).congr (fun x _=>by
      change e x i-P x i+P x i=e x i
      exact sub_add_cancel _ _)
  refine ⟨ep,e0,fun i=>?_⟩
  exact ((QS.sub (YS.cross e0)) i).congr (fun x hx=>(congrArg (fun v:V3=>v i) (read x hx).2).symm)

#print axioms c30rTod5_the_same_original_two_physical_Maxwell_rows_solve_their_actual_electric_error_by_one_true_scalar_inverse
#print axioms c30rTod5_a_true_subunit_Maxwell_pair_has_the_weighted_original_electric_error_and_magnetic_slot_at_all_orders
end
end EMClassification.Tod4
