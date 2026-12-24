import integration_tod3.RecoveryActualStaticSameFieldHessianZero

/-! The time-first orientation in the C30R field convention
reads the signed electric block with its original minus sign.
The spatial stress consumer is insensitive to this sign, without
changing the actual Maxwell field or its physical charges. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem actual_negative_twoform_preserves_same_Maxwell_stress
    (G F : Cov2) (z : SpaceTimeModel) (i j : Ix4) :
    emStress G (fun y=> -F y) z i j=emStress G F z i j := by
  have K (a b : Ix4) : raiseTwo G (fun y=> -F y) z a b= -raiseTwo G F z a b := by
    unfold raiseTwo
    simp only [Matrix.neg_apply,mul_neg,Finset.sum_neg_distrib]
  unfold emStress
  simp_rw [Matrix.neg_apply,K,neg_mul, mul_neg,neg_neg]

theorem actual_recovery_static_original_negative_electric_spatial_stress
    (h : SpatialCov2) (N : SpaceModel→ℝ) (F : Cov2) (z : SpaceTimeModel)
    (h1 : h (actualRecoveryProductSpace z)=1) (N0 : N (actualRecoveryProductSpace z)≠0)
    (e : Tangent) (ff : F z 0 0=0)
    (f0 : ∀ a : Ix3,F z 0 a.succ= -(N (actualRecoveryProductSpace z)*e a))
    (f1 : ∀ a : Ix3,F z a.succ 0=N (actualRecoveryProductSpace z)*e a)
    (f2 : ∀ a b : Ix3,F z a.succ b.succ=0) (i j : Ix3) :
    2*emStress (actualRecoveryStaticWritten (fun y=>N y^2) h) F z i.succ j.succ=
      sq3 e*(1:SpinRealMatrix) i j-2*e i*e j := by
  rw [←actual_negative_twoform_preserves_same_Maxwell_stress _ F z i.succ j.succ]
  exact actual_recovery_static_same_electric_spatial_stress h N (fun y=> -F y) z h1 N0 e
    (by simp only [Matrix.neg_apply,ff,neg_zero])
    (fun a=>by simp only [Matrix.neg_apply,f0,neg_neg])
    (fun a=>by simp only [Matrix.neg_apply,f1])
    (fun a b=>by simp only [Matrix.neg_apply,f2,neg_zero]) i j

#print axioms actual_negative_twoform_preserves_same_Maxwell_stress
#print axioms actual_recovery_static_original_negative_electric_spatial_stress
end
end EMClassification.Tod3.Recovery