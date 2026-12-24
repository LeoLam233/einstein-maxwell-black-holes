import C30RTod5TheSameOriginalMaxwellPairNeedsOnlyItsTrueSingleSubunitTravelDenominatorForAllWeightedJetsR4

namespace EMClassification.Tod4
open Set Filter Function Metric
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
local notation "E" => SpaceModel
local notation "SV" => C30RTod5TrueWeightedVector
local notation "SS" => C30RTod5TrueWeightedScalar

theorem c30rTod5_the_same_two_real_Maxwell_pairs_pay_both_native_outer_signed_errors_with_all_weighted_words
    (Y P Q P₁ Q₁ e b e₁ b₁ c X g:E→V3)
    (p j bpot m:E→ℝ)(R:ℝ)(R1:1≤R)
    (Y1:SV R 1 1 Y)(P0:SV R 0 0 P)(Q1:SV R 1 1 Q)
    (Psmall:SV R 2 2 P₁)(Qsmall:SV R 2 2 Q₁)
    (pg:SV R 2 2 (fun x=>P x-g x))
    (p0:SS R 0 0 p)(j0:SS R 0 0 j)
    (bM:SS R 1 1 (fun x=>bpot x/m x))
    (xM:SV R 1 1 (fun x=>(m x)⁻¹ • X x))
    (h:∀x:E,R<‖x‖→
      P x=e x-cross3 (Y x) (b x) ∧ Q x=b x+cross3 (Y x) (e x) ∧
      P₁ x=e₁ x-cross3 (Y x) (b₁ x) ∧ Q₁ x=b₁ x+cross3 (Y x) (e₁ x) ∧
      0<m x ∧ m x • c x=b x+(p x • b₁ x)-(j x • e₁ x))
    (subunit:∀x:E,R<‖x‖→(1/2:ℝ)≤1-sq3 (Y x)):
    SV R 1 1 b ∧ SV R 2 2 e₁ ∧ SV R 2 2 b₁ ∧
    (∀a:ℝ,SV R 2 2 (fun x=>e x-(bpot x/2) • c x-(a/2) • cross3 (X x) (c x)-g x)):=by
  let O:=restActualExteriorOpen R
  obtain ⟨eP,e0,b1⟩:=c30rTod5_a_true_subunit_Maxwell_pair_has_the_weighted_original_electric_error_and_magnetic_slot_at_all_orders
    Y P Q e b R R1 Y1 P0 Q1 (fun x hx=>⟨(h x hx).1,(h x hx).2.1⟩) subunit
  have P₁0:SV R 0 0 P₁:=fun i=>(Psmall i).trade.trade
  have Q₁1:SV R 1 1 Q₁:=fun i=>(Qsmall i).trade
  obtain ⟨e₁P,_,_⟩:=c30rTod5_a_true_subunit_Maxwell_pair_has_the_weighted_original_electric_error_and_magnetic_slot_at_all_orders
    Y P₁ Q₁ e₁ b₁ R R1 Y1 P₁0 Q₁1 (fun x hx=>⟨(h x hx).2.2.1,(h x hx).2.2.2.1⟩) subunit
  have e₁2:SV R 2 2 e₁:=by
    intro i
    exact ((e₁P i).add (Psmall i)).congr (fun x _=>by
      change e₁ x i-P₁ x i+P₁ x i=e₁ x i
      exact sub_add_cancel _ _)
  have cr₁:SV R 2 2 (fun x=>cross3 (Y x) (e₁ x)):=fun i=>((Y1.cross e₁2) i).trade
  have b₁2:SV R 2 2 b₁:=by
    intro i
    refine ((Qsmall.sub cr₁) i).congr (fun x hx=>?_ )
    change (Q₁ x-cross3 (Y x) (e₁ x)) i=b₁ x i
    rw [(h x hx).2.2.2.1,add_sub_cancel_right]
  let C:=fun x=>b x+(p x • b₁ x)-(j x • e₁ x)
  have C1:SV R 1 1 C:=by
    have q:SV R 2 2 (fun x=>p x • b₁ x-j x • e₁ x):=
      (C30RTod5TrueWeightedVector.smul p0 b₁2).sub (C30RTod5TrueWeightedVector.smul j0 e₁2)
    intro i
    exact ((b1 i).add (q i).trade).congr (fun x _=>by
      change b x i+(p x*b₁ x i-j x*e₁ x i)=b x i+p x*b₁ x i-j x*e₁ x i
      ring)
  have eG:SV R 2 2 (fun x=>e x-g x):=by
    intro i
    exact ((eP i).add (pg i)).congr (fun x _=>by
      change e x i-P x i+(P x i-g x i)=e x i-g x i
      ring)
  let U:=fun x=>((1/2:ℝ)*(bpot x/m x)) • C x
  have U2:SV R 2 2 U:=C30RTod5TrueWeightedVector.smul (bM.scale (1/2)) C1
  let V:=fun x=>cross3 ((m x)⁻¹ • X x) (C x)
  have V2:SV R 2 2 V:=xM.cross C1
  refine ⟨b1,e₁2,b₁2,fun a i=>?_⟩
  have Za:SV R 2 2 (fun x=>(a/2) • V x):=C30RTod5TrueWeightedVector.smul
    (C30RTod5TrueWeightedScalar.const R (a/2)) V2
  refine (((eG.sub U2).sub Za) i).congr (fun x hx=>?_ )
  have m0:0<m x:=(h x hx).2.2.2.2.1
  have mc:m x • c x=C x:=(h x hx).2.2.2.2.2
  have ceq:c x=(m x)⁻¹ • C x:=by
    rw [←mc,smul_smul,inv_mul_cancel₀ m0.ne',one_smul]
  have beq:(bpot x/2) • c x=U x:=by
    rw [ceq,smul_smul]
    have aeq:(bpot x/2)*(m x)⁻¹=(1/2:ℝ)*(bpot x/m x):=by ring
    exact congrArg (fun a:ℝ=>a • C x) aeq
  have zeq:V x=cross3 (X x) (c x):=by
    dsimp only [V]
    rw [ceq,actual_outer_cross3_smul_left,actual_outer_cross3_smul_right]
  change ((e x-g x)-U x-(a/2) • V x) i=
    (e x-(bpot x/2) • c x-(a/2) • cross3 (X x) (c x)-g x) i
  rw [←beq,zeq]
  simp only [Pi.sub_apply,Pi.smul_apply]
  ring

#print axioms c30rTod5_the_same_two_real_Maxwell_pairs_pay_both_native_outer_signed_errors_with_all_weighted_words
end
end EMClassification.Tod4
