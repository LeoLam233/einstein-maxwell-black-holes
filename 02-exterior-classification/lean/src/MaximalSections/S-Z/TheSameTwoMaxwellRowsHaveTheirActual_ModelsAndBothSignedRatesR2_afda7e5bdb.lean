import C30RTod5BothOriginalSignedOuterMaxwellErrorsKeepEveryPhysicalWeightedWordOfTheSameTwoMeasuredPairs
import C30RTod5TheSameSmoothOriginalFieldRetainsAllPhysicalWordRatesAcrossBothPossibleChartHandsR2

namespace EMClassification.Tod4
open Set Filter Function Metric
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "E" => SpaceModel
local notation "SV" => C30RTod5TrueWeightedVector
local notation "SS" => C30RTod5TrueWeightedScalar

def c30rTod5PhysicalMaxwellERead (Y P Q:V3):V3:=
  P+(1/(1-sq3 Y)) • (cross3 Y Q-(dot3 Y P) • Y+(sq3 Y) • P)

def c30rTod5PhysicalMaxwellBRead (Y P Q:V3):V3:=
  Q-cross3 Y (c30rTod5PhysicalMaxwellERead Y P Q)

theorem c30rTod5_the_true_single_denominator_Maxwell_reader_actually_solves_each_original_row
    (Y P Q:V3)(sub:0<1-sq3 Y):
    let e:=c30rTod5PhysicalMaxwellERead Y P Q
    let b:=c30rTod5PhysicalMaxwellBRead Y P Q
    P=e-cross3 Y b ∧ Q=b+cross3 Y e:=by
  intro e b
  have B:b=Q-cross3 Y e:=rfl
  refine ⟨?_,by rw [B,sub_add_cancel]⟩
  have c₀ (u v:V3):(cross3 u v) 0=u 1*v 2-u 2*v 1:=rfl
  have c₁ (u v:V3):(cross3 u v) 1=u 2*v 0-u 0*v 2:=rfl
  have c₂ (u v:V3):(cross3 u v) 2=u 0*v 1-u 1*v 0:=rfl
  have ne:1-(Y 0*Y 0+Y 1*Y 1+Y 2*Y 2)≠0:=sub.ne'
  let w:V3:=e-cross3 Y b
  change P=w
  have h0:P 0=w 0:=by
    simp only [w,b,e,c30rTod5PhysicalMaxwellBRead,c30rTod5PhysicalMaxwellERead,c₀,c₁,c₂,
      Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,sq3,dot3,one_div]
    generalize hd : 1-(Y 0*Y 0+Y 1*Y 1+Y 2*Y 2) = D
    have dn:D≠0:=hd ▸ ne
    field_simp [dn]
    rw [←hd]
    ring
  have h1:P 1=w 1:=by
    simp only [w,b,e,c30rTod5PhysicalMaxwellBRead,c30rTod5PhysicalMaxwellERead,c₀,c₁,c₂,
      Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,sq3,dot3,one_div]
    generalize hd : 1-(Y 0*Y 0+Y 1*Y 1+Y 2*Y 2) = D
    have dn:D≠0:=hd ▸ ne
    field_simp [dn]
    rw [←hd]
    ring
  have h2:P 2=w 2:=by
    simp only [w,b,e,c30rTod5PhysicalMaxwellBRead,c30rTod5PhysicalMaxwellERead,c₀,c₁,c₂,
      Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,sq3,dot3,one_div]
    generalize hd : 1-(Y 0*Y 0+Y 1*Y 1+Y 2*Y 2) = D
    have dn:D≠0:=hd ▸ ne
    field_simp [dn]
    rw [←hd]
    ring
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem c30rTod5_the_two_measured_Maxwell_rows_have_only_their_own_literal_electric_and_magnetic_readings
    (Y P Q e b:V3)(p:P=e-cross3 Y b)(q:Q=b+cross3 Y e)(pos:0<1-sq3 Y):
      e=c30rTod5PhysicalMaxwellERead Y P Q ∧ b=c30rTod5PhysicalMaxwellBRead Y P Q:=by
  obtain ⟨a,d⟩:=c30rTod5_the_same_original_two_physical_Maxwell_rows_solve_their_actual_electric_error_by_one_true_scalar_inverse Y P Q e b p q pos
  have h:e=c30rTod5PhysicalMaxwellERead Y P Q:=by
    calc
      e=P+(e-P):=by abel
      _=_:=congrArg (fun v:V3=>P+v) a
  exact ⟨h,by rw [d,h];rfl⟩

def c30rTod5PhysicalMaxwellSignedError (Y P Q P₁ Q₁ X g:V3)(p j b m hand:ℝ):V3:=
  let e:=c30rTod5PhysicalMaxwellERead Y P Q
  let B:=c30rTod5PhysicalMaxwellBRead Y P Q
  let e₁:=c30rTod5PhysicalMaxwellERead Y P₁ Q₁
  let B₁:=c30rTod5PhysicalMaxwellBRead Y P₁ Q₁
  let c:=m⁻¹ • (B+p • B₁-j • e₁)
  e-(b/2) • c-(hand/2) • cross3 X c-g

theorem c30rTod5_each_continuous_physical_Maxwell_hand_model_has_all_the_original_signed_weighted_error_words
    (Y P Q P₁ Q₁ X g:E→V3)(p j b m:E→ℝ)(R:ℝ)(R1:1≤R)
    (Y1:SV R 1 1 Y)(P0:SV R 0 0 P)(Q1:SV R 1 1 Q)
    (Psmall:SV R 2 2 P₁)(Qsmall:SV R 2 2 Q₁)
    (pg:SV R 2 2 (fun x=>P x-g x))
    (p0:SS R 0 0 p)(j0:SS R 0 0 j)
    (bM:SS R 1 1 (fun x=>b x/m x))
    (xM:SV R 1 1 (fun x=>(m x)⁻¹ • X x))
    (mp:∀x:E,R<‖x‖→0<m x)(sub:∀x:E,R<‖x‖→(1/2:ℝ)≤1-sq3 (Y x)):
    ∀ hand:ℝ,SV R 2 2 (fun x=>c30rTod5PhysicalMaxwellSignedError
      (Y x) (P x) (Q x) (P₁ x) (Q₁ x) (X x) (g x) (p x) (j x) (b x) (m x) hand):=by
  let e:=fun x=>c30rTod5PhysicalMaxwellERead (Y x) (P x) (Q x)
  let B:=fun x=>c30rTod5PhysicalMaxwellBRead (Y x) (P x) (Q x)
  let e₁:=fun x=>c30rTod5PhysicalMaxwellERead (Y x) (P₁ x) (Q₁ x)
  let B₁:=fun x=>c30rTod5PhysicalMaxwellBRead (Y x) (P₁ x) (Q₁ x)
  let C:=fun x=>B x+p x • B₁ x-j x • e₁ x
  let c:=fun x=>(m x)⁻¹ • C x
  have h(x:E)(hx:R<‖x‖):
      P x=e x-cross3 (Y x) (B x) ∧ Q x=B x+cross3 (Y x) (e x) ∧
      P₁ x=e₁ x-cross3 (Y x) (B₁ x) ∧ Q₁ x=B₁ x+cross3 (Y x) (e₁ x) ∧
      0<m x ∧ m x • c x=B x+p x • B₁ x-j x • e₁ x:=by
    have pos:0<1-sq3 (Y x):=(by norm_num:(0:ℝ)<1/2).trans_le (sub x hx)
    obtain ⟨A,B⟩:=c30rTod5_the_true_single_denominator_Maxwell_reader_actually_solves_each_original_row (Y x) (P x) (Q x) pos
    obtain ⟨F,G⟩:=c30rTod5_the_true_single_denominator_Maxwell_reader_actually_solves_each_original_row (Y x) (P₁ x) (Q₁ x) pos
    exact ⟨A,B,F,G,mp x hx,by dsimp only [c];rw [smul_smul,mul_inv_cancel₀ (mp x hx).ne',one_smul]⟩
  exact (c30rTod5_the_same_two_real_Maxwell_pairs_pay_both_native_outer_signed_errors_with_all_weighted_words
    Y P Q P₁ Q₁ e B e₁ B₁ c X g p j b m R R1 Y1 P0 Q1 Psmall Qsmall pg p0 j0 bM xM h sub).2.2.2

theorem c30rTod5_the_two_solved_models_register_their_own_same_true_signed_electric_error_before_any_derivative
    (Y P Q P₁ Q₁ X g e B e₁ B₁ c:V3)(p j b m hand:ℝ)
    (h:P=e-cross3 Y B ∧ Q=B+cross3 Y e ∧
      P₁=e₁-cross3 Y B₁ ∧ Q₁=B₁+cross3 Y e₁ ∧ 0<m ∧ m • c=B+p • B₁-j • e₁)
    (pos:0<1-sq3 Y):
    e-(b/2) • c-(hand/2) • cross3 X c-g=
      c30rTod5PhysicalMaxwellSignedError Y P Q P₁ Q₁ X g p j b m hand:=by
  obtain ⟨eEq,bEq⟩:=c30rTod5_the_two_measured_Maxwell_rows_have_only_their_own_literal_electric_and_magnetic_readings
    Y P Q e B h.1 h.2.1 pos
  obtain ⟨fEq,gEq⟩:=c30rTod5_the_two_measured_Maxwell_rows_have_only_their_own_literal_electric_and_magnetic_readings
    Y P₁ Q₁ e₁ B₁ h.2.2.1 h.2.2.2.1 pos
  have ce:c=m⁻¹ • (B+p • B₁-j • e₁):=by
    rw [←h.2.2.2.2.2,smul_smul,inv_mul_cancel₀ h.2.2.2.2.1.ne',one_smul]
  rw [ce,eEq,bEq,fEq,gEq]
  rfl

#print axioms c30rTod5_the_true_single_denominator_Maxwell_reader_actually_solves_each_original_row
#print axioms c30rTod5_the_two_measured_Maxwell_rows_have_only_their_own_literal_electric_and_magnetic_readings
#print axioms c30rTod5_each_continuous_physical_Maxwell_hand_model_has_all_the_original_signed_weighted_error_words
#print axioms c30rTod5_the_two_solved_models_register_their_own_same_true_signed_electric_error_before_any_derivative
end
end EMClassification.Tod4
