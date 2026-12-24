import integration_tod3.RecoveryActualTheSamePhysicalZeroSpinCostOnTheLocalNativeSectionForcesItsOriginalSpacetimePrimitive

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRotation StationaryRicci ChartCovariance StationaryTransform StationaryPrimitive PairedGeometry SwitchedFlux EMClassification.PairedFlux
open scoped Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

theorem actual_recovery_the_normal_contraction_zero_in_one_full_true_triad_is_zero_in_every_frame_with_the_same_normal
    (B J J':FourMatrix) (unit:IsUnit J.det) (sk:∀i j,B i j= -B j i)
    (n:J *ᵥ frameUnit 0=J' *ᵥ frameUnit 0) (sp:∀i:Ix3,(J.transpose*B*J) 0 i.succ=0) :
    ∀i:Ix4,(J'.transpose*B*J') 0 i=0 := by
  have bt:B.transpose= -B:=by ext i j;exact sk j i
  let U:=J.transpose*B*J
  have ut:U.transpose= -U:=by
    simp only [U,Matrix.transpose_mul,Matrix.transpose_transpose,bt,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  have diag:U 0 0= -U 0 0:=congrArg (fun F:FourMatrix=>F 0 0) ut
  have all (k:Ix4) : (J.transpose*B*J) 0 k=0:=Fin.cases (by change U 0 0=0;linarith only [diag]) sp k
  have rb:(J.transpose*B*J)*J⁻¹=J.transpose*B:=by rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv J unit,Matrix.mul_one]
  have cov (a:Ix4):(J.transpose*B) 0 a=0:=by rw [←rb];simp only [Matrix.mul_apply,all,zero_mul,Finset.sum_const_zero]
  have col (Q:FourMatrix) : Q *ᵥ frameUnit 0=fun i=>Q i 0:=by funext i;simp [Matrix.mulVec,dotProduct,frameUnit,Pi.single_apply,mul_ite]
  have same (a:Ix4):J' a 0=J a 0:=congrFun (((col J').symm.trans n.symm).trans (col J)) a
  have eq (a:Ix4):(J'.transpose*B) 0 a=(J.transpose*B) 0 a:=by simp only [Matrix.mul_apply,Matrix.transpose_apply,same]
  intro i
  rw [Matrix.mul_apply]
  simp only [eq,cov,zero_mul,Finset.sum_const_zero]

def ActualRecoveryOneMeasuredOriginalNativePositiveStaticBook
    (G F₁ F₂:Cov2) (Ω₀:SpaceTimeModel→Matrix Ix3 Ix3 ℝ) (sg:ℝ) (x:SpaceTimeModel) : Prop :=
  let N:=restMassTrueGraphLapse G x
  let n:=restMassTrueGraphNormal G x
  ∃J:FourMatrix,ηLorentzFour=J.transpose*G x*J ∧ 0<sg*J.det ∧ J *ᵥ frameUnit 0=n.ofLp ∧
    (∀a:Ix3,J 0 a.succ=0) ∧
    let c:=actualRecoveryNativeCurvatureInTrueFrame (Ω₀ x) J
    let e:=actualPairElectricWritten F₁ x J
    let b:=actualPairMagneticWritten G F₁ x J sg
    let B:=actualPairMagneticWritten G F₂ x J sg
    ∃K:M3,matrixSq K+sq3 e+sq3 b+sq3 c=0 ∧ B+b=(N+1/2) • c

theorem actual_recovery_a_single_original_normal_frame_and_its_zero_spin_cost_supplies_the_genuine_book_in_all_frames
    (G F₁ F₂:Cov2) (Ω₀:SpaceTimeModel→Matrix Ix3 Ix3 ℝ) (sg:ℝ) (x:SpaceTimeModel)
    (sk:∀i j,F₁ x i j= -F₁ x j i) (sc:∀i j,Ω₀ x i j= -Ω₀ x j i)
    (meas:ActualRecoveryOneMeasuredOriginalNativePositiveStaticBook G F₁ F₂ Ω₀ sg x) :
    actualRecoveryNativeMeasuredPositiveStaticBook G F₁ F₂ Ω₀ sg x := by
  obtain ⟨J,_,jo,jn,jh,K,price,mag⟩:=meas
  let e:=actualPairElectricWritten F₁ x J
  let b:=actualPairMagneticWritten G F₁ x J sg
  let B:=actualPairMagneticWritten G F₂ x J sg
  let c:=actualRecoveryNativeCurvatureInTrueFrame (Ω₀ x) J
  change matrixSq K+sq3 e+sq3 b+sq3 c=0 at price
  have k:=matrixSq_nonneg K
  have e0:e=0:=(norm_sq3_zero e).mp (by linarith only [price,k,norm_sq3_nonneg e,norm_sq3_nonneg b,norm_sq3_nonneg c])
  have b0:b=0:=(norm_sq3_zero b).mp (by linarith only [price,k,norm_sq3_nonneg e,norm_sq3_nonneg b,norm_sq3_nonneg c])
  have c0:c=0:=(norm_sq3_zero c).mp (by linarith only [price,k,norm_sq3_nonneg e,norm_sq3_nonneg b,norm_sq3_nonneg c])
  change B+b=(restMassTrueGraphLapse G x+1/2) • c at mag
  rw [b0,c0,add_zero,smul_zero] at mag
  have hz:=actual_recovery_curvature_measured_in_any_invertible_real_spatial_frame_has_no_missing_components (Ω₀ x) (actualRecoveryNativeSpatialFrameBlock J)
    (actual_recovery_a_genuine_adapted_frame_restricts_to_an_invertible_spatial_coframe J sg jo jh) sc c0
  have dsk (F:Cov2):∀i j,physicalPointDual (G x) (F x) sg i j= -physicalPointDual (G x) (F x) sg j i:=by
    rw [←writtenFixedHodge_eq_physical G F sg x]
    exact writtenFixedHodge_skew G F sg x
  have U:IsUnit J.det:=isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (ne_of_gt jo))
  intro J' _ _ jn'
  have mv (T:FourMatrix) (t:∀i j,T i j= -T j i)
      (pre:(fun i:Ix3=> -((J.transpose*T*J) 0 i.succ))=0) :
      (fun i:Ix3=> -((J'.transpose*T*J') 0 i.succ))=0:=by
    have z:=actual_recovery_the_normal_contraction_zero_in_one_full_true_triad_is_zero_in_every_frame_with_the_same_normal T J J' U t (jn.trans jn'.symm)
      (fun i=>neg_eq_zero.mp (congrFun pre i))
    funext i;rw [z,neg_zero];rfl
  have ea:actualPairElectricWritten F₁ x J'=0:=mv (F₁ x) sk e0
  have ba:actualPairMagneticWritten G F₁ x J' sg=0:=mv _ (dsk F₁) b0
  have Bb:actualPairMagneticWritten G F₂ x J' sg=0:=mv _ (dsk F₂) mag
  have ca:actualRecoveryNativeCurvatureInTrueFrame (Ω₀ x) J'=0:=by
    rw [hz]
    funext i
    simp [actualRecoveryNativeCurvatureInTrueFrame,horizontalCurvatureDensityRead]
  refine ⟨0,?_,?_⟩
  · rw [ea,ba,ca];simp [matrixSq,matrixDot,sq3,dot3]
  · rw [Bb,ba,ca,add_zero,smul_zero]

#print axioms actual_recovery_the_normal_contraction_zero_in_one_full_true_triad_is_zero_in_every_frame_with_the_same_normal
#print axioms actual_recovery_a_single_original_normal_frame_and_its_zero_spin_cost_supplies_the_genuine_book_in_all_frames
end
end EMClassification.Tod3.Recovery