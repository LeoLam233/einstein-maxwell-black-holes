import TOD2_NORM_ACTUAL_PHYSICAL_TRANSVERSE_COORDS_R3
import TOD2_NORM_ACTUAL_ARBITRARY_HEIGHT_PLANE_WITH_SLOPE
import TOD2_NORM_TRUE_HEIGHT_PHYSICAL_RADIUS_PRICES_R3

/-! A(w,x)=∂v(x)+q(x,Z+v(x)+w) on the same unscaled
physical collar. Its w derivative is exactly the original
∂z q, and therefore pays no second derivative of v. -/
namespace EMClassification
open Set Filter Function RadialLiftIVP
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4590
set_option maxHeartbeats 3550000
local notation "E" => SpaceModel
local notation "U" => NormTransverseCylinder
local notation "X" => NormPlane

def normActualTransverseShiftOffPlane
    (q:E→Fin 2→ℝ) (Z:ℝ) (v:X→ℝ) (a:U) (i:Fin 2) : ℝ :=
  fderiv ℝ v a.2 (normTruePlanarEndpointAxis i)+q (normPhysicalUnscaledTransverseCollar Z v a) i

theorem norm_actual_transverse_A_and_Aw_same_q_axis
    (q:E→Fin 2→ℝ) (Z:ℝ) (v:X→ℝ) (a:U)
    (vr:ContDiffAt ℝ 2 v a.2)
    (qr:∀i,DifferentiableAt ℝ (fun y=>q y i) (normPhysicalUnscaledTransverseCollar Z v a)) (i:Fin 2) :
    DifferentiableAt ℝ (fun y=>normActualTransverseShiftOffPlane q Z v y i) a ∧
      fderiv ℝ (fun y=>normActualTransverseShiftOffPlane q Z v y i) a ((1,0):U)=
        normActualOrdinaryPartial (fun y=>q y i) (endUnitAxis 2) (normPhysicalUnscaledTransverseCollar Z v a) := by
  let J := normPhysicalUnscaledTransverseCollar Z v
  let b := normTruePlanarEndpointAxis i
  let G := fun y:X=>fderiv ℝ v y b
  let S := ContinuousLinearMap.snd ℝ ℝ X
  have gR : DifferentiableAt ℝ G a.2 :=
    ((vr.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const).differentiableAt (by decide)
  have jR := (norm_actual_physical_collar_map_is_C2 Z v a vr).differentiableAt (by decide)
  have f₁ := gR.hasFDerivAt.comp a S.hasFDerivAt
  have f₂ := (qr i).hasFDerivAt.comp a jR.hasFDerivAt
  have A := f₁.add f₂
  refine ⟨A.differentiableAt,?_⟩
  have j : fderiv ℝ J a (1,0)=endUnitAxis (2:Ix3) := by
    have e := norm_actual_physical_w_and_horizontal_axes Z v a (vr.differentiableAt (by decide)) 0 1
    simpa [J,normOriginalPlanarPhysicalPoint] using e
  have R := congrArg (fun T:U→L[ℝ]ℝ=>T (1,0)) A.fderiv
  change fderiv ℝ (fun y=>normActualTransverseShiftOffPlane q Z v y i) a (1,0)=
    fderiv ℝ G a.2 0+fderiv ℝ (fun y=>q y i) (J a) (fderiv ℝ J a (1,0)) at R
  rw [j,map_zero,zero_add] at R
  exact R

theorem norm_actual_transverse_graph_shift_A_Aw_from_original_phase
    (q:E→Fin 2→ℝ) (Z:ℝ) (v:X→ℝ) (x:X) (δ K L A:ℝ)
    (z0:0<Z) (za:A<Z/2) (d0:0<δ) (k0:0≤K) (_l0:0≤L)
    (vr:ContDiff ℝ 2 v) (vamp:∀x,|v x|≤normTransverseRadius Z x/4)
    (slope:∀i,|fderiv ℝ v x (normTruePlanarEndpointAxis i)|≤L*(normTransverseRadius Z x)^(-δ:ℝ))
    (B:∀y:E,A<‖y‖→∀i:Fin 2,NormWeightedCartesianJet
      (fun w=>q w i) 0 y (K*‖y‖^(-δ:ℝ)) (K*‖y‖^(-1-δ:ℝ)) (K*‖y‖^(-2-δ:ℝ))) :
    let R := normTransverseRadius Z x
    ∀i:Fin 2, |normActualTransverseShiftOffPlane q Z v (0,x) i|≤(L+K*2^δ)*R^(-δ:ℝ) ∧
      |fderiv ℝ (fun y=>normActualTransverseShiftOffPlane q Z v y i) (0,x) ((1,0):U)|≤
        K*2^(1+δ:ℝ)*R^(-1-δ:ℝ) := by
  intro R i
  let J := normPhysicalUnscaledTransverseCollar Z v
  let u := normPhysicalTransverseCollarPoint Z v (0,x)
  have e : u=J (0,x) := by
    have a := norm_actual_physical_unscaled_same_collar Z z0 v (0,x)
    have c : normNormalizedFromPhysicalTransverse Z (0,x)=(0,x) := by simp [normNormalizedFromPhysicalTransverse]
    rw [c] at a
    exact a
  have pC : (0,x)∈normOriginalTransverseUnitCollar (1/4) := by
    change (0:ℝ)∈Ioo (-(1/4)) (1/4)
    norm_num
  have t := norm_physical_normalized_collar_stays_far Z z0 v (0,x) vamp pC
  have up : A<‖J (0,x)‖ := e ▸ za.trans_le t.1
  have rp : 0<R := norm_transverse_radius_positive Z z0 x
  have comp (k:ℝ) (hk:0≤k) : ‖J (0,x)‖^(-k:ℝ)≤2^k*R^(-k:ℝ) :=
    norm_physical_height_power_transfer R ‖J (0,x)‖ k rp (e ▸ t.2.1) hk
  have d := B (J (0,x)) up
  have a := norm_actual_transverse_A_and_Aw_same_q_axis q Z v (0,x) vr.contDiffAt
    (fun i=>(d i).reg.differentiableAt (by decide)) i
  constructor
  · unfold normActualTransverseShiftOffPlane
    apply (abs_add_le _ _).trans
    have Q := (d i).value
    rw [sub_zero] at Q
    have T := Q.trans (mul_le_mul_of_nonneg_left (comp δ d0.le) k0)
    exact (add_le_add (slope i) T).trans_eq (by ring)
  · rw [a.2]
    have t := comp (1+δ) (by positivity)
    rw [show -(1+δ)= -1-δ by ring] at t
    exact ((d i).first 2).trans ((mul_le_mul_of_nonneg_left t k0).trans_eq (by ring))

end
end EMClassification
#print axioms EMClassification.norm_actual_transverse_A_and_Aw_same_q_axis
#print axioms EMClassification.norm_actual_transverse_graph_shift_A_Aw_from_original_phase
