import C30RTod5TheSameTwoMaxwellRowsHaveTheirActualUniqueSingleDenominatorRealModelsAndBothSignedRatesR2
import _native_ldh_flux_15.C30RSeatFluxActualSlot

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.PairedGeometry
open Tod3.C30RSeatFlux EMClassification.PairedFlux
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "E" => SpaceModel
local notation "SS" => C30RTod5TrueWeightedScalar
local notation "SV" => C30RTod5TrueWeightedVector

theorem c30rTod5_the_same_original_four_true_Maxwell_rows_normalize_by_only_their_own_positive_normal_lapse
    (n:ℝ)(X e B e₁ B₁ dP db dp dj:V3)(np:0<n)
    (raw:dP=n • e-cross3 X B ∧ db=(-n) • B-cross3 X e ∧
      dp=(-n) • e₁+cross3 X B₁ ∧ dj=(-n) • B₁-cross3 X e₁):
    let Y:=n⁻¹ • X
    n⁻¹ • dP=e-cross3 Y B ∧ (-n⁻¹) • db=B+cross3 Y e ∧
      (-n⁻¹) • dp=e₁-cross3 Y B₁ ∧ (-n⁻¹) • dj=B₁+cross3 Y e₁:=by
  intro Y
  have no:n⁻¹*n=1:=inv_mul_cancel₀ np.ne'
  have po:(-n⁻¹)*(-n)=1:=by rw [neg_mul_neg,no]
  refine ⟨?_,?_,?_,?_⟩
  · rw [raw.1,smul_sub,smul_smul,no,one_smul]
    exact congrArg (fun v:V3=>e-v) (actual_outer_cross3_smul_left n⁻¹ X B).symm
  · rw [raw.2.1,smul_sub,smul_smul,po,one_smul,neg_smul,sub_neg_eq_add]
    exact congrArg (fun v:V3=>B+v) (actual_outer_cross3_smul_left n⁻¹ X e).symm
  · rw [raw.2.2.1,smul_add,smul_smul,po,one_smul,neg_smul,←sub_eq_add_neg]
    exact congrArg (fun v:V3=>e₁-v) (actual_outer_cross3_smul_left n⁻¹ X B₁).symm
  · rw [raw.2.2.2,smul_sub,smul_smul,po,one_smul,neg_smul,sub_neg_eq_add]
    exact congrArg (fun v:V3=>B₁+v) (actual_outer_cross3_smul_left n⁻¹ X e₁).symm

theorem c30rTod5_the_same_globally_smooth_measured_Maxwell_error_gets_all_true_original_word_rates_from_its_two_actual_local_hands
    (F:ℝ→E→V3)(Y P Q P₁ Q₁ X g:E→V3)(p j b m:E→ℝ)(R:ℝ)(R1:1≤R)
    (Y1:SV R 1 1 Y)(P0:SV R 0 0 P)(Q1:SV R 1 1 Q)
    (Psmall:SV R 2 2 P₁)(Qsmall:SV R 2 2 Q₁)
    (pg:SV R 2 2 (fun x=>P x-g x))
    (p0:SS R 0 0 p)(j0:SS R 0 0 j)
    (bM:SS R 1 1 (fun x=>b x/m x))
    (xM:SV R 1 1 (fun x=>(m x)⁻¹ • X x))
    (mp:∀x:E,R<‖x‖→0<m x)
    (sub:∀x:E,R<‖x‖→(1/2:ℝ)≤1-sq3 (Y x) ∧ (1/2:ℝ)≤1-sq3 ((-1:ℝ) • Y x))
    (smooth:∀s:ℝ,∀i:Ix3,ContDiffOn ℝ ∞ (fun x=>F s x i) (restActualExteriorOpen R))
    (read:∀x:E,R<‖x‖→∀s:ℝ,
      F s x=c30rTod5PhysicalMaxwellSignedError (Y x) (P x) (Q x) (P₁ x) (Q₁ x) (X x) (g x) (p x) (j x) (b x) (m x) s ∨
      F s x=c30rTod5PhysicalMaxwellSignedError ((-1:ℝ) • Y x) (P x) (Q x) (P₁ x) (Q₁ x)
        ((-1:ℝ) • X x) (g x) (p x) (j x) (b x) (m x) s):
    ∀s:ℝ,SV R 2 2 (F s):=by
  have pos:=c30rTod5_each_continuous_physical_Maxwell_hand_model_has_all_the_original_signed_weighted_error_words
    Y P Q P₁ Q₁ X g p j b m R R1 Y1 P0 Q1 Psmall Qsmall pg p0 j0 bM xM mp (fun x hx=>(sub x hx).1)
  let Y':=fun x=>(-1:ℝ) • Y x
  let X':=fun x=>(-1:ℝ) • X x
  have Y1':SV R 1 1 Y':=fun i=>(Y1 i).scale (-1)
  have X1':SV R 1 1 (fun x=>(m x)⁻¹ • X' x):=by
    intro i
    refine ((xM i).scale (-1)).congr (fun x _=>?_ )
    change (-1:ℝ)*((m x)⁻¹*X x i)=(m x)⁻¹*((-1:ℝ)*X x i)
    ring
  have neg:=c30rTod5_each_continuous_physical_Maxwell_hand_model_has_all_the_original_signed_weighted_error_words
    Y' P Q P₁ Q₁ X' g p j b m R R1 Y1' P0 Q1 Psmall Qsmall pg p0 j0 bM X1' mp (fun x hx=>(sub x hx).2)
  intro s i
  exact c30rTod5_the_two_actual_Maxwell_frame_hands_transfer_their_common_weighted_terms_to_the_one_smooth_original_field
    (fun x=>F s x i) _ _ (smooth s i) (pos s i) (neg s i)
      (fun x hx=>(read x hx s).imp (congrArg (fun v:V3=>v i)) (congrArg (fun v:V3=>v i)))

#print axioms c30rTod5_the_same_original_four_true_Maxwell_rows_normalize_by_only_their_own_positive_normal_lapse
#print axioms c30rTod5_the_same_globally_smooth_measured_Maxwell_error_gets_all_true_original_word_rates_from_its_two_actual_local_hands
end
end EMClassification.Tod4
