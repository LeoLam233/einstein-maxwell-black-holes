import integration_tod3.RecoveryActualRoundCylinderHodge
import integration_tod3.RecoveryActualSZeroStationaryInverse
import TOD4_WEDGE_STRESS_ON_VECTORS_R2

/-! Arbitrary tangent evaluations of the very same written real
metric and complex electromagnetic forms. The Hodge calculation
supplies the imaginary component of the actual second field. -/
namespace EMClassification.Tod3.Recovery
open Inverse KNConverse StationaryTransform Tod4
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

def actualWrittenComplexEval (F : Two) (v w : Inverse.V4) : ℂ :=
  (frameTwoEval (complexReMatrix F) v w:ℂ)+
    Complex.I*(frameTwoEval (complexImMatrix F) v w:ℂ)

theorem actual_written_complex_eval_sum (F : Two) (v w : Inverse.V4) :
    actualWrittenComplexEval F v w = ∑ i,∑ j,(v i:ℂ)*(w j:ℂ)*F i j := by
  apply Complex.ext
  · simp [actualWrittenComplexEval,frameTwoEval_read,Complex.re_sum,Complex.mul_re,Complex.mul_im,
      complexReMatrix]
  · simp [actualWrittenComplexEval,frameTwoEval_read,Complex.im_sum,Complex.mul_re,Complex.mul_im,
      complexImMatrix]

theorem actual_written_complex_eval_scale (F : Two) (v w : Inverse.V4) (c : ℂ) :
    actualWrittenComplexEval (scaleForm c F) v w=c*actualWrittenComplexEval F v w := by
  rw [actual_written_complex_eval_sum,actual_written_complex_eval_sum]
  simp only [Finset.mul_sum,scaleForm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actual_written_complex_eval_pull (F : Two) (v w : Inverse.V4) (A : R4) :
    actualWrittenComplexEval (realFrameComplexPull A F) v w=actualWrittenComplexEval F (A*ᵥv) (A*ᵥw) := by
  have hR : complexReMatrix (realFrameComplexPull A F)=A.transpose*complexReMatrix F*A := by
    ext i j
    exact actual_rank_complex_as_real_Pull A F i j
  have hI : complexImMatrix (realFrameComplexPull A F)=A.transpose*complexImMatrix F*A := by
    ext i j
    exact actual_rank_complex_as_imag_Pull A F i j
  unfold actualWrittenComplexEval
  rw [hR,hI,frameTwoEval_pull,frameTwoEval_pull]

theorem actual_round_transformed_metric_arbitrary (Δ a s : ℝ) (v w : Inverse.V4) :
    frameTwoEval (actualRoundCylinderMetricMatrix Δ a s) v w=cylinderMetric Δ a s v w := by
  simp [frameTwoEval_read,actualRoundCylinderMetricMatrix,cylinderMetric,Fin.sum_univ_four,div_eq_mul_inv]
  ring

theorem actual_round_transformed_electric_arbitrary (v w : Inverse.V4) :
    frameTwoEval actualKNSeedElectricTwo v w=wedgeEval (fun z=>z 1) (fun z=>z 0) v w := by
  simp [frameTwoEval_read,actualKNSeedElectricTwo,wedgeEval,Fin.sum_univ_four]
  ring

theorem actual_round_transformed_magnetic_arbitrary (a s : ℝ) (v w : Inverse.V4) :
    frameTwoEval (actualRoundCylinderMagneticMatrix a s) v w=
      s*wedgeEval (fun z=>z 2) (fun z=>z 3-a*z 0) v w := by
  simp [frameTwoEval_read,actualRoundCylinderMagneticMatrix,wedgeEval,Fin.sum_univ_four]
  ring

theorem actual_round_transformed_complex_same_cylinder
    (g : Cov2) (P : SpaceTimeModel→Two) (x : SpaceTimeModel) (Δ a s : ℝ)
    (d : Δ≠0) (s0 : 0<s)
    (g0 : g x=actualRoundCylinderMetricMatrix Δ a s)
    (pR : readRealTwo P x=actualKNSeedElectricTwo) (pD : IsWrittenSelfDual g P x)
    (v w : Inverse.V4) :
    actualWrittenComplexEval (P x) v w=cylinderSelfDual a s v w := by
  have R : complexReMatrix (P x)=actualKNSeedElectricTwo := pR
  have I := actual_writtenHodge_as_physicalPoint g P x pD.1
  rw [g0,R,actual_round_same_cylinder_hodge Δ a s d s0] at I
  unfold actualWrittenComplexEval cylinderSelfDual
  rw [R,←I,actual_round_transformed_electric_arbitrary,actual_round_transformed_magnetic_arbitrary]

theorem actual_written_selfDual_zero_from_real (g : Cov2) (P : SpaceTimeModel→Two)
    (x : SpaceTimeModel) (pD : IsWrittenSelfDual g P x) (pR : readRealTwo P x=0) :
    P x=0 := by
  have R : complexReMatrix (P x)=0 := pR
  have I := actual_writtenHodge_as_physicalPoint g P x pD.1
  rw [R] at I
  have D : physicalPointDual (g x) 0 1=0 := by
    ext i j
    simp [physicalPointDual,signedHodgeMatrix]
  rw [D] at I
  funext i j
  apply Complex.ext
  · exact congrArg (fun W : R4=>W i j) R
  · exact congrArg (fun W : R4=>W i j) I.symm

#print axioms actual_written_complex_eval_pull
#print axioms actual_round_transformed_metric_arbitrary
#print axioms actual_round_transformed_complex_same_cylinder
#print axioms actual_written_selfDual_zero_from_real
end
end EMClassification.Tod3.Recovery