import TOD2_NORM_ACTUAL_NORMALIZED_SHIFT_JETS_R6
import TOD2_NORM_ACTUAL_NORMALIZED_SPATIAL_JETS_R5
import TOD2_NORM_ACTUAL_SHIFT_QUOTIENT_JETS_R5
import TOD2_NORM_ACTUAL_NULL_LAPSE_ALIGNED_O2_R4

/-! One original H, one limiting covector, one fixed time
scale and rotation, and one far radius. The f, b, h, and q
jets assembled here all belong to that same phase of C30R. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Manifold Topology ContDiff BigOperators
noncomputable section
set_option maxRecDepth 4480
set_option maxHeartbeats 3800000
local notation "E" => SpaceModel
local notation "D" => normActualOrdinaryPartial

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace E S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem norm_original_null_same_metric_phase
    (p : Ix4→ℝ) (R A δ : ℝ) (A0 : 0<A) (δ0 : 0<δ) (δH : δ≤H.selectedEnd.exponent)
    (future : p 0<0) (null : ∑i:Ix3,(p i.succ)^2=(p 0)^2)
    (val : ∀x:E,R≤‖x‖→‖H.normOriginalGlobalKillingRows x‖≤A ∧
      ‖H.normOriginalGlobalKillingRows x-p‖≤A*‖x‖^(-H.selectedEnd.exponent:ℝ))
    (jets : ∀x:E,R<‖x‖→
      (∀i:Ix4,∀j:Ix3,|D (fun y=>H.normOriginalGlobalKillingRows y i) (endUnitAxis j) x|≤
        A*‖x‖^(-1-H.selectedEnd.exponent:ℝ)) ∧
      ∀i:Ix4,∀j k:Ix3,|D (D (fun y=>H.normOriginalGlobalKillingRows y i) (endUnitAxis j))
        (endUnitAxis k) x|≤A*‖x‖^(-2-H.selectedEnd.exponent:ℝ)) :
    ∃Q:E→L[ℝ]E, Function.Involutive Q ∧
      (∀u v:E,inner ℝ (Q u) (Q v)=inner ℝ u v) ∧
      ∃R₀≥max H.R 1,∃C>0,∀x:E,R₀<‖x‖→
        let a := -p 0
        let f := H.normActualNormalizedNullLapse a Q
        let b := H.normActualNormalizedNullShift a Q
        let h := H.normActualNormalizedSpatialMetric Q
        let q := normActualTransverseShiftRatio b
        let W := fun n:ℝ=>C*‖x‖^(-n-δ:ℝ)
        0<f x ∧ NormWeightedCartesianJet f 0 x (W 0) (W 1) (W 2) ∧
        (∀i:Ix3,NormWeightedCartesianJet (fun y=>b y i) (if i=2 then 1 else 0) x (W 0) (W 1) (W 2)) ∧
        (∀i j:Ix3,NormWeightedCartesianJet (fun y=>h y i j) (if i=j then 1 else 0) x (W 0) (W 1) (W 2)) ∧
        1/2≤b x (2:Ix3) ∧
        ∀i:Fin 2,NormWeightedCartesianJet (fun y=>q y i) 0 x (W 0) (W 1) (W 2) := by
  obtain ⟨Q,Qi,Qp,Qa,Rf,rf,Cf,cf,F⟩ :=
    H.norm_actual_normalized_null_lapse_O2 p R A δ A0 δ0 δH future null val
  have rates (x:E) (hx:R<‖x‖) :
      (∀i:Ix4,|H.normOriginalGlobalKillingRows x i-p i|≤A*‖x‖^(-H.selectedEnd.exponent:ℝ)) ∧
      (∀i:Ix4,∀j:Ix3,|D (fun y=>H.normOriginalGlobalKillingRows y i) (endUnitAxis j) x|≤
        A*‖x‖^(-1-H.selectedEnd.exponent:ℝ)) ∧
      ∀i:Ix4,∀j k:Ix3,|D (D (fun y=>H.normOriginalGlobalKillingRows y i) (endUnitAxis j))
        (endUnitAxis k) x|≤A*‖x‖^(-2-H.selectedEnd.exponent:ℝ) := by
    refine ⟨fun i=>?_,(jets x hx).1,(jets x hx).2⟩
    exact (norm_le_pi_norm (H.normOriginalGlobalKillingRows x-p) i).trans (val x hx.le).2
  let a := -p 0
  let b := H.normActualNormalizedNullShift a Q
  obtain ⟨Rb,rb,Cb,cb,B⟩ := H.norm_actual_normalized_null_shift_O2 p a R A δ
    (neg_pos.mpr future) A0 δH Q Qp Qa rates
  obtain ⟨Rh,rh,Ch,ch,G⟩ := H.norm_actual_normalized_spatial_O2 δ δH Q Qp
  obtain ⟨Rq,rq,Cq,cq,Dq⟩ := norm_actual_outer_shift_ratio_O2 b Rb Cb δ cb δ0 B
  let R₀ := max Rf (max Rh Rq)
  let C := Cf+Cb+Ch+Cq
  refine ⟨Q,Qi,Qp,R₀,rf.trans (le_max_left _ _),C,by positivity,?_⟩
  intro x hx
  have fFar : Rf<‖x‖ := (le_max_left Rf (max Rh Rq)).trans_lt hx
  have hFar : Rh<‖x‖ := ((le_max_left Rh Rq).trans (le_max_right Rf (max Rh Rq))).trans_lt hx
  have qFar : Rq<‖x‖ := ((le_max_right Rh Rq).trans (le_max_right Rf (max Rh Rq))).trans_lt hx
  have bFar : Rb<‖x‖ := ((le_max_left Rb 1).trans rq).trans_lt qFar
  have mono (P n:ℝ) (hP:P≤C) : P*‖x‖^(-n-δ:ℝ)≤C*‖x‖^(-n-δ:ℝ) :=
    mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg (norm_nonneg _) _)
  have up (f:E→ℝ) (a P:ℝ) (HP:P≤C)
      (j:NormWeightedCartesianJet f a x
        (P*‖x‖^(-0-δ:ℝ)) (P*‖x‖^(-1-δ:ℝ)) (P*‖x‖^(-2-δ:ℝ))) :
      NormWeightedCartesianJet f a x
        (C*‖x‖^(-0-δ:ℝ)) (C*‖x‖^(-1-δ:ℝ)) (C*‖x‖^(-2-δ:ℝ)) :=
    ⟨j.reg,j.value.trans (mono P 0 HP),fun i=>(j.first i).trans (mono P 1 HP),
      fun i j'=>(j.second i j').trans (mono P 2 HP)⟩
  obtain ⟨fr,fp,fv,fd,fdd⟩ := F x fFar
  refine ⟨fp,up _ _ Cf (by dsimp [C];linarith only [cb,ch,cq]) ⟨fr,?_,fd,fdd⟩,
    fun i=>up _ _ Cb (by dsimp [C];linarith only [cf,ch,cq]) (?_),
    fun i j=>up _ _ Ch (by dsimp [C];linarith only [cf,cb,cq]) (?_),
    (Dq x qFar).1,fun i=>up _ _ Cq (by dsimp [C];linarith only [cf,cb,ch]) (?_)⟩
  · simpa only [sub_zero,abs_of_pos fp,neg_zero,zero_sub] using fv
  · simpa only [neg_zero,zero_sub] using B x bFar i
  · simpa only [neg_zero,zero_sub] using G x hFar i j
  · simpa only [neg_zero,zero_sub] using (Dq x qFar).2 i

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_original_null_same_metric_phase
