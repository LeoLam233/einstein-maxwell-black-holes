import TOD2_NORM_ACTUAL_COLLAR_TWIST_PHYSICAL_GERM_R2
import TOD2_NORM_ACTUAL_DB_FRAME_DETERMINANT_R3
import TOD2_NORM_ACTUAL_NORMAL_FRAME_UNIFORM_SLOT_PRICE_R4
import TOD2_NORM_ACTUAL_PLANE_SHIFT_READS_ITS_RADIAL_GAUGE_R2
import TOD2_NORM_ACTUAL_DB_CURL_POINTWISE_PRICE_R9

/-! The radial shift price has all geometric inputs produced
from the same true phase, same tilted section, and original db.
The stated remaining bounds are ordinary scalar estimates. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP Tod4
open scoped Matrix BigOperators ContDiff
noncomputable section
set_option maxRecDepth 4890
set_option maxHeartbeats 4700000
local notation "E" => SpaceModel
local notation "U" => NormTransverseCylinder
local notation "X" => NormPlane

theorem norm_actual_phase_graph_curl_paid_by_true_D_lapse
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ)
    (Z:ℝ) (v:X→ℝ) (x:X) (τ R K W:ℝ)
    (vr:ContDiffAt ℝ 2 v x)
    (τ0:0≤τ) (τ1:τ≤1/720) (r0:0<R) (k1:1≤K) (w0:0≤W)
    (phase:let y := normPhysicalUnscaledTransverseCollar Z v (0,x)
      0<f y ∧ DifferentiableAt ℝ f y ∧ (∀i,DifferentiableAt ℝ (fun z=>b z i) y) ∧
      (h y)ᵀ=h y ∧ 1/2≤b y 2 ∧
      (∀i j:Ix3,|h y i j-(if i=j then 1 else 0)|≤τ) ∧
      ∀i:Fin 2,|normActualTransverseShiftRatio b y i|≤τ)
    (Aprice:∀i,|normActualTransverseShiftOffPlane (normActualTransverseShiftRatio b) Z v (0,x) i|≤K)
    (Awprice:∀i,
      |fderiv ℝ (fun a=>normActualTransverseShiftOffPlane (normActualTransverseShiftRatio b) Z v a i) (0,x) (1,0)|≤W)
    (Cprice:let y := normPhysicalUnscaledTransverseCollar Z v (0,x)
      ∀i j:Fin 2,|normActualRawPhaseC (normActualStationaryRawPhaseField f b h y) i j|≤K)
    (Lprice:let y := normPhysicalUnscaledTransverseCollar Z v (0,x)
      ∀i:Fin 2,|normActualNativeEllOfRawWords f b h y i|≤K/R) :
    let J := normPhysicalUnscaledTransverseCollar Z v
    let a : U := (0,x)
    let y := J a
    let q := normActualTransverseShiftRatio b
    let A := normActualPhysicalTiltOnPlane q Z v
    let G := normActualOrdinaryPartial f (endUnitAxis 2) y
    let grad := normGrad (fun x=>f (J (0,x))) x
    let D := normActualNativeTwistCutWords f b h y (2:Ix3).succ
    |killingTailPlanarCurl A x|≤96*|D|+
      64*K*(|grad.1|+|grad.2|+2*K*|G|+|f y|/R)+W*(|((A x).1)|+|((A x).2)|) := by
  intro J a y q A G grad D
  obtain ⟨f0,fr,br,hS,B,hh,hq⟩ := phase
  have τ₂ : τ≤(1:ℝ)/48 := τ1.trans (by norm_num)
  let O := fun i:Ix3=>normActualNativeTwistCutWords f b h y i.succ
  let V := fun i:Fin 2=>fderiv ℝ v x (normTruePlanarEndpointAxis i)
  let TA := normActualTransverseShiftOffPlane q Z v
  let c := normActualRawPhaseC (normActualStationaryRawPhaseField f b h y)
  let l := normActualNativeEllOfRawWords f b h y
  let Y := normActualFixedSpatialUnitShift (h y) (b y)
  let N := normActualFixedSpatialLapse (f y) (h y) (b y)
  let M := normGramPositiveInverseRootAt (normActualStationaryGramCoordinates (h y) (b y))
  let m := M 0 0*M 1 1-M 0 1*M 1 0
  let S := normTransverseActualHorizontal (b y)
  let db := normOriginalSpatialPair (fun i j=>normStationaryActualShiftCurl b y i j) (S 0) (S 1)
  let da := fun i:Fin 2=>fderiv ℝ (fun z=>TA z i) a (1,0)
  let df := fun i:Fin 2=>normActualOrdinaryPartial f (endUnitAxis i.castSucc) y+V i*G
  let Ω := fun i:Fin 2=>O i.castSucc+V i*D
  have p := norm_actual_true_stationary_normal_frame_uniform_values (f y) τ (b y) (h y) f0 τ0 τ1 hS B hh hq
  obtain ⟨_,_,_,_,_,_,_,_,_,_,mp,_,_,_,_,_⟩ :=
    norm_actual_fixed_stationary_frame_from_same_phase (f y) τ (b y) (h y) f0 τ0 τ₂ hS B hh hq
  have mm : 1/2≤m := norm_actual_transverse_det_lower_bound M
    (fun i j=>(mp i j).trans (by linarith only [τ1]))
  have b0 : b y 2≠0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) B)
  have dQ (i:Fin 2) : DifferentiableAt ℝ (fun z=>q z i) y := by
    change DifferentiableAt ℝ (fun z:E=>b z i.castSucc/b z 2) y
    simp only [div_eq_mul_inv]
    have A : DifferentiableAt ℝ (fun z:E=>b z i.castSucc) y := br i.castSucc
    have B : DifferentiableAt ℝ (fun z:E=>b z (2:Ix3)) y := br 2
    exact A.mul (B.inv b0)
  have cu := norm_actual_planar_tilt_curl_intrinsic_reads_collar q Z v x vr dQ
  have dbRead : db=b y 2*(killingTailPlanarCurl A x-TA a 0*da 1+TA a 1*da 0) := by
    rw [cu]
    exact norm_actual_physical_tilt_curl_same_db b Z v a vr br b0
  have Ydb : O ⬝ᵥ Y=N*m*db :=
    norm_actual_transverse_same_db_Y_row f b h y τ f0 τ0 τ₂ hS B hh hq
  have twist : Ω=D • TA a+c *ᵥ (df-G • TA a)+f y • l :=
    norm_actual_same_original_point_planar_twist f b h y τ f0 τ0 τ₂ hS B hh hq V
  have q1 (i:Fin 2) : |q y i|≤1 := (hq i).trans (τ1.trans (by norm_num))
  have cPrice := norm_actual_db_to_planar_curl_pointwise_price (TA a) df l Ω V (q y) da c O Y
    (f y) D G R K W N (b y 2) m (killingTailPlanarCurl A x) db r0 k1 w0
    B p.1 mm q1 Aprice p.2.1 Cprice Lprice Awprice rfl (fun _=>rfl) (fun _=>rfl) twist Ydb dbRead
  have H (i:Fin 2) : fderiv ℝ (fun p:X=>f (J (0,p))) x (normTruePlanarEndpointAxis i)=df i := by
    let I : X→L[ℝ]U := ContinuousLinearMap.inr ℝ ℝ X
    have j := (norm_actual_physical_collar_map_is_C2 Z v a vr).differentiableAt (by decide)
    have p := fr.hasFDerivAt.comp a j.hasFDerivAt
    have e := congrArg (fun L:X→L[ℝ]ℝ=>L (normTruePlanarEndpointAxis i)) (p.comp x I.hasFDerivAt).fderiv
    have ueq : I (normTruePlanarEndpointAxis i)=normTransverseHorizDirection i := by fin_cases i <;> rfl
    have eq : fderiv ℝ (fun p:X=>f (J (0,p))) x (normTruePlanarEndpointAxis i)=
        fderiv ℝ (f∘J) a (I (normTruePlanarEndpointAxis i)) := by
      exact e.trans (by rw [p.fderiv,ContinuousLinearMap.comp_apply])
    rw [eq,ueq]
    exact (norm_actual_collar_lapse_ordinary_rows f Z v a vr fr i).2
  have e₀ : df 0=grad.1 := (H 0).symm
  have e₁ : df 1=grad.2 := (H 1).symm
  rw [e₀,e₁] at cPrice
  exact cPrice

end
end EMClassification
#print axioms EMClassification.norm_actual_phase_graph_curl_paid_by_true_D_lapse
