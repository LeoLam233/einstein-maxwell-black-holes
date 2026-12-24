import C30RTod5TheOriginalOuterWeightedFieldsKeepTheirOwnDerivativeAndPureCoefficientUnderTrueRadiusRestrictionsR2
import C30RTod5TheOriginalLinearHarmonicRadiusRemovesOneWeightedOrderWithoutChangingItsLogarithmicWeightR2
import C30RTod5TheSameActualConformalGraphMetricGivesPureFullOrderWordsForItsLiteralSpinFrameAndCoframeR3
import integration_tod3.SpinActualNativeConformalFrame

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "E" => SpaceModel
local notation "SS" => C30RTod5TrueWeightedScalar
local notation "SV" => C30RTod5TrueWeightedVector

theorem c30rTod5_the_same_conformal_dual_frame_raises_the_original_optical_travel_covector_with_exactly_its_native_weight
    (h:E→SpinRealMatrix)(L:E→ℝ)(W:E→V3)(R:ℝ)(R1:1≤R)
    (Ll:SS R 0 0 (fun x=>L x/‖x‖))
    (W2:SV R 2 1 W)
    (legal:∀x:E,R<‖x‖→0<L x ∧ (∀i j,h x i j=h x j i) ∧
      (∀v:V3,v≠0→0<spinPhysicalQuadratic (h x) v))
    (frame:∀i j,SS R 0 0 (fun x=>actualSpinFrame (nativeSpinConformalMetric h L x) i j)):
    SV R 1 1 (fun x=>(actualSpinFrame (h x)).transpose *ᵥ W x):=by
  let G:=nativeSpinConformalMetric h L
  let J:=fun x=>(actualSpinFrame (G x)).transpose
  let Wr:=fun x:E=>‖x‖ • W x
  have wr:SV R 1 1 Wr:=fun i=>
    c30rTod5_multiplying_by_the_same_true_original_harmonic_radius_removes_exactly_one_weighted_grade R1 (W2 i)
  have raised:SV R 1 1 (fun x=>J x *ᵥ Wr x):=
    c30rTod5_the_same_true_three_by_three_frame_multiplies_all_graded_original_vector_slots J Wr (fun i j=>frame j i) wr
  have raw:=C30RTod5TrueWeightedVector.smul Ll raised
  intro i
  refine (raw i).congr (fun x hx=>?_ )
  obtain ⟨lp,sy,po⟩:=legal x hx
  have rp:0<‖x‖:=zero_lt_one.trans (R1.trans_lt hx)
  have F:=actual_native_spin_dual_frame_conformal (h x) (L x) lp sy po
  have f(i j:Ix3):actualSpinFrame (h x) i j=L x*actualSpinFrame (G x) i j:=by
    have r:=congrArg (fun g:SpinRealMatrix=>g i j) F
    change actualSpinFrame (G x) i j=(L x)⁻¹*actualSpinFrame (h x) i j at r
    rw [r,←mul_assoc,mul_inv_cancel₀ lp.ne',one_mul]
  change (L x/‖x‖)*(J x *ᵥ Wr x) i=((actualSpinFrame (h x)).transpose *ᵥ W x) i
  simp only [J,Wr,Matrix.mulVec,Matrix.transpose_apply,dotProduct,Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul,f]
  field_simp [rp.ne'] <;> ring

theorem c30rTod5_the_actual_native_optical_travel_pays_both_signed_normalized_shifts_and_the_inverse_lapse_correction_at_every_word
    (Z:E→V3)(L m:E→ℝ)(R:ℝ)(R1:1≤R)
    (Z1:SV R 1 1 Z)(Ll:SS R 0 0 (fun x=>L x/‖x‖))
    (mi:SS R 0 0 (fun x=>(m x/‖x‖)⁻¹))
    (mp:∀x:E,R<‖x‖→0<m x):
    let a:=fun x=>(Real.sqrt (1+sq3 (Z x)))⁻¹
    let Y:=fun x=>a x • Z x
    let X:=fun x=>L x • Z x
    ∃ T≥R,1≤T ∧ SS T 0 0 a ∧ SS T 2 2 (fun x=>a x-1) ∧
      SV T 1 1 Y ∧ SV T 1 1 (fun x=>(m x)⁻¹ • X x) ∧
      ∀x:E,T<‖x‖→(1/2:ℝ)≤1-sq3 (Y x) ∧ (1/2:ℝ)≤1-sq3 ((-1:ℝ) • Y x):=by
  intro a Y X
  let q:=fun x=>sq3 (Z x)
  let D:=fun x=>1+q x
  have q2:SS R 2 2 q:=Z1.dot Z1
  obtain ⟨T,TR,tiny⟩:=q2.tailSmall 1 zero_lt_one
  have rt:R≤T:=(le_max_left _ _).trans TR
  have t1:1≤T:=R1.trans rt
  have unit(x:E)(hx:T<‖x‖):1≤D x ∧ D x≤2:=by
    have hq:0≤q x:=norm_sq3_nonneg _
    have ht:|q x|<1:=tiny x hx
    refine ⟨le_add_of_nonneg_right hq,?_⟩
    dsimp only [D]
    linarith only [(abs_lt.mp ht).2]
  have D0:SS T 0 0 D:=(C30RTod5TrueWeightedScalar.const T 1).add ((q2.restrict rt).trade.trade)
  have sid:ContDiffOn ℝ ∞ (fun x:ℝ=>x) (Ioi (0:ℝ)):=contDiffOn_id
  have ssm:ContDiffOn ℝ ∞ Real.sqrt (Ioi (0:ℝ)):=
    sid.sqrt (fun t ht=>(show 0<t from ht).ne')
  have fa:ContDiffOn ℝ ∞ (fun t:ℝ=>(Real.sqrt t)⁻¹) (Ioi (0:ℝ)):=
    ssm.inv (fun t ht=>(Real.sqrt_pos.mpr (show 0<t from ht)).ne')
  have fb:ContDiffOn ℝ ∞ (fun t:ℝ=>(Real.sqrt t*(Real.sqrt t+1))⁻¹) (Ioi (0:ℝ)):=
    (ssm.mul (ssm.add contDiffOn_const)).inv (fun t ht=>
      mul_ne_zero (Real.sqrt_pos.mpr (show 0<t from ht)).ne'
        (add_pos (Real.sqrt_pos.mpr (show 0<t from ht)) zero_lt_one).ne')
  have a0:SS T 0 0 a:=D0.thenSmooth t1 1 2 zero_lt_one (by norm_num) unit _ fa
  let B:=fun x=>(Real.sqrt (D x)*(Real.sqrt (D x)+1))⁻¹
  have B0:SS T 0 0 B:=D0.thenSmooth t1 1 2 zero_lt_one (by norm_num) unit _ fb
  have cor:SS T 2 2 (fun x=>a x-1):=by
    refine (((q2.restrict rt).mul B0).scale (-1)).congr (fun x hx=>?_ )
    have dp:0<D x:=zero_lt_one.trans_le (unit x hx).1
    have sp:0<Real.sqrt (D x):=Real.sqrt_pos.mpr dp
    have sq:(Real.sqrt (D x))^2=1+q x:=Real.sq_sqrt dp.le
    change (-1:ℝ)*(q x*(Real.sqrt (D x)*(Real.sqrt (D x)+1))⁻¹)=(Real.sqrt (D x))⁻¹-1
    field_simp [sp.ne',(add_pos sp zero_lt_one).ne']
    nlinarith only [sq]
  have Y1:SV T 1 1 Y:=C30RTod5TrueWeightedVector.smul a0 (fun i=>(Z1 i).restrict rt)
  have Xm:SV T 1 1 (fun x=>(m x)⁻¹ • X x):=by
    have k:=C30RTod5TrueWeightedVector.smul ((Ll.restrict rt).mul (mi.restrict rt)) (fun i=>(Z1 i).restrict rt)
    intro i
    refine (k i).congr (fun x hx=>?_ )
    have rp:0<‖x‖:=zero_lt_one.trans (t1.trans_lt hx)
    change (L x/‖x‖)*(m x/‖x‖)⁻¹*Z x i=(m x)⁻¹*(L x*Z x i)
    field_simp [rp.ne',(mp x (rt.trans_lt hx)).ne'] <;> ring
  refine ⟨T,rt,t1,a0,cor,Y1,Xm,fun x hx=>?_ ⟩
  have dp:0<D x:=zero_lt_one.trans_le (unit x hx).1
  have small:q x≤1:=(abs_lt.mp (tiny x hx)).2.le
  have gy:sq3 (Y x)≤1/2:=by
    change sq3 (a x • Z x)≤1/2
    rw [actual_outer_sq3_scale]
    change (Real.sqrt (D x))⁻¹ ^ 2*q x≤1/2
    rw [inv_pow,Real.sq_sqrt dp.le,inv_mul_eq_div]
    apply (div_le_iff₀ dp).2
    dsimp only [D]
    linarith only [small]
  have neg:sq3 ((-1:ℝ) • Y x)=sq3 (Y x):=by rw [actual_outer_sq3_scale];ring
  exact ⟨by linarith only [gy],by rw [neg];linarith only [gy]⟩

#print axioms c30rTod5_the_same_conformal_dual_frame_raises_the_original_optical_travel_covector_with_exactly_its_native_weight
#print axioms c30rTod5_the_actual_native_optical_travel_pays_both_signed_normalized_shifts_and_the_inverse_lapse_correction_at_every_word
end
end EMClassification.Tod4
