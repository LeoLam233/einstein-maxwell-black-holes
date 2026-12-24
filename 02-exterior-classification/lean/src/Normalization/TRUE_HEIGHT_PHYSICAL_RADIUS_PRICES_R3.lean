import TOD2_NORM_ACTUAL_HEIGHT_VERTICAL_SOURCE_R4
import TOD2_NORM_TRUE_HEIGHT_AMPLITUDE_PROFILE_R4
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Move the actual q and its ordinary vertical derivative
from the original physical radius to the radius used by the
same saturated radial path. Both paths stay in one far
physical graph strip. -/
namespace EMClassification.RadialLiftIVP
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4380
set_option maxHeartbeats 2250000
local notation "E" => SpaceModel
local notation "X" => NormPlane

theorem norm_physical_height_power_transfer (R r e : ℝ)
    (R0 : 0<R) (lo : R/2≤r) (e0 : 0≤e) :
    r^(-e:ℝ)≤2^e*R^(-e:ℝ) := by
  have p := Real.rpow_le_rpow_of_nonpos (half_pos R0) lo (neg_nonpos.mpr e0)
  refine p.trans_eq ?_
  rw [Real.div_rpow R0.le (by norm_num : (0:ℝ)≤2)]
  rw [div_eq_mul_inv,←Real.rpow_neg (by norm_num : (0:ℝ)≤2),neg_neg]
  ring

theorem norm_actual_saturated_height_real_q_input
    (q : E→Fin 2→ℝ) (Z A C δ : ℝ) (hZ : 0<Z) (large : A<Z/2)
    (C0 : 0≤C) (δ0 : 0<δ)
    (hq : ∀p:E,A<‖p‖→∀i:Fin 2,NormWeightedCartesianJet (fun w=>q w i) 0 p
      (C*‖p‖^(-δ:ℝ)) (C*‖p‖^(-1-δ:ℝ)) (C*‖p‖^(-2-δ:ℝ))) :
    let K := C*(2^δ+2^(1+δ))
    ContDiff ℝ (1+1) (normOriginalSaturatedHeightActual q Z) ∧
    (∀t:ℝ,∀x:X,∀y:ℝ,‖normOriginalSaturatedHeightActual q Z (t,(x,y))‖≤
      2*normOriginalPlanarRadius x*K*(normTransverseRadius Z (t • x))^(-δ:ℝ)) ∧
    ∀t:ℝ,∀x:X,
      let L := K*(normTransverseRadius Z (t • x))^(-1-δ:ℝ)
      (∀y:ℝ,‖fderiv ℝ (normOriginalSaturatedHeightActual q Z) (t,(x,y)) (0,(0,1))‖≤
        2*normOriginalPlanarRadius x*L) ∧
      ∀y y':ℝ,‖normOriginalSaturatedHeightActual q Z (t,(x,y))-
        normOriginalSaturatedHeightActual q Z (t,(x,y'))‖≤2*normOriginalPlanarRadius x*L*‖y-y'‖ := by
  intro K
  have a0 : 0≤(2:ℝ)^δ := Real.rpow_nonneg (by norm_num) _
  have a1 : 0≤(2:ℝ)^(1+δ:ℝ) := Real.rpow_nonneg (by norm_num) _
  have K0 : 0≤K := mul_nonneg C0 (add_nonneg a0 a1)
  have k0 : C*2^δ≤K := by
    dsimp only [K]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right a1) C0
  have k1 : C*2^(1+δ:ℝ)≤K := by
    dsimp only [K]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left a0) C0
  have reg := norm_original_saturated_F_C2_of_actual_far_q q Z A hZ large (fun p hp i=>(hq p hp i).reg)
  refine ⟨reg,?_,?_⟩
  · intro t x y
    let R := normTransverseRadius Z (t • x)
    let p := normOriginalHeightPhasePoint Z (t,(x,y))
    have R0 : 0<R := norm_transverse_radius_positive Z hZ _
    have Y := norm_original_height_phasePoint_actual_far Z hZ (t,(x,y))
    have pFar : A<‖p‖ := large.trans_le Y.1
    have P (i : Fin 2) : |q p i|≤K*R^(-δ:ℝ) := by
      have u := norm_physical_height_power_transfer R ‖p‖ δ R0 Y.2.1 δ0.le
      have bound : |q p i|≤C*‖p‖^(-δ:ℝ) := by simpa only [sub_zero] using (hq p pFar i).value
      exact (bound.trans ((mul_le_mul_of_nonneg_left u C0).trans_eq (by ring))).trans
        (mul_le_mul_of_nonneg_right k0 (Real.rpow_nonneg R0.le _))
    change ‖-(x.1*q p 0+x.2*q p 1)‖≤2*normOriginalPlanarRadius x*K*R^(-δ:ℝ)
    rw [Real.norm_eq_abs]
    exact (norm_actual_planar_height_linear_contraction_size x (q p 0,q p 1)
      (K*R^(-δ:ℝ)) (P 0) (P 1)).trans_eq (by ring)
  · intro t x L
    let R := normTransverseRadius Z (t • x)
    have R0 : 0<R := norm_transverse_radius_positive Z hZ _
    have l0 : 0≤L := mul_nonneg K0 (Real.rpow_nonneg R0.le _)
    have near (y : ℝ) : A<‖normOriginalHeightPhasePoint Z (t,(x,y))‖ :=
      large.trans_le (norm_original_height_phasePoint_actual_far Z hZ _).1
    refine norm_actual_saturated_height_vertical_and_difference q Z t L hZ l0 x
      (fun y i=>(hq _ (near y) i).reg.differentiableAt (by decide)) ?_ reg
    intro y i
    let p := normOriginalHeightPhasePoint Z (t,(x,y))
    have Y := norm_original_height_phasePoint_actual_far Z hZ (t,(x,y))
    have t := norm_physical_height_power_transfer R ‖p‖ (1+δ) R0 Y.2.1 (by positivity)
    have v : |fderiv ℝ (fun p=>q p i) p (endUnitAxis (2:Ix3))|≤C*‖p‖^(-(1+δ):ℝ) := by
      simpa only [normActualOrdinaryPartial,show -(1+δ)= -1-δ by ring] using (hq p (near y) i).first 2
    have algebra : C*(2^(1+δ:ℝ)*R^(-(1+δ):ℝ))=(C*2^(1+δ:ℝ))*R^(-1-δ:ℝ) := by
      rw [show -(1+δ)= -1-δ by ring,←mul_assoc]
    exact ((v.trans (mul_le_mul_of_nonneg_left t C0)).trans_eq algebra).trans
      (mul_le_mul_of_nonneg_right k1 (Real.rpow_nonneg R0.le _))

end
end EMClassification.RadialLiftIVP
#print axioms EMClassification.RadialLiftIVP.norm_physical_height_power_transfer
#print axioms EMClassification.RadialLiftIVP.norm_actual_saturated_height_real_q_input

