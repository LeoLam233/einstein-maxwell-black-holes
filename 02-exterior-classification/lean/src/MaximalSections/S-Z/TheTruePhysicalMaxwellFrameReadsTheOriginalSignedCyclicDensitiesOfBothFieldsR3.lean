
import C30RTod5TheActualFutureKillingLapseFixesTheSignOfThePhysicalScreenDensityInItsNativeProductR4
import C30RTod5ThePhysicallyOrientedCoframeGivesTheSameIntrinsicDivergenceEvenInAReversedChartR3
import C30RSeatHorizontalSignedNorm

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Tod3.PairedGeometry Tod3.SwitchedFlux
open scoped Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false

private theorem c30rTod5_same_raw_spatial_pair_in_changed_screen_basis
    (F : Cov2) (z : SpaceTimeModel) (e : Ix3→SpaceTimeModel) (C : (Matrix Ix3 Ix3 ℝ)) (i j : Ix3) :
    chartB F z (∑ k,C k i • e k) (∑ k,C k j • e k) =
      (C.transpose*(Matrix.of (fun k l=>chartB F z (e k) (e l)))*C) i j := by
  simp only [map_sum,map_add,map_smul,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Fin.sum_univ_three]
  ring

/-- A positive original lapse and the same physical Hodge ε together
determine the signed density of the original three coordinate lifts.
This identifies all written cyclic fluxes with the actual measured
electric and magnetic fields. It keeps the sign in the density even
when the physical chart is orientation reversing. -/
theorem c30rTod5_the_same_native_oriented_tetrad_reads_both_physical_cyclic_densities
    (A B : Cov2) (z n : SpaceTimeModel) (e : Ix3→SpaceTimeModel)
    (h C : (Matrix Ix3 Ix3 ℝ)) (a N : ℝ) (X : V3) (ε : ℝ) (eps : ε=1 ∨ ε= -1)
    (ap : 0<a) (Np : 0<N) (hC : IsUnit C.det) (gh : C.transpose*h*C=1)
    (det : (A z).det<0) (alt : ∀ i j,B z i j= -B z j i)
    (axes : ∀ i j,(e j) i.succ=(1:(Matrix Ix3 Ix3 ℝ)) i j) :
    let E := fun i=>∑ j,C j i • e j
    let T : Ix4→SpaceTimeModel := Fin.cases n E
    let J := (normFrameRows T).transpose
    let S := C⁻¹
    let rho := ε*Real.sqrt h.det
    let Bdual := fun y=>physicalPointDual (A y) (B y) ε
    let Elec := actualPairElectricWritten B z J
    let Mag := actualPairMagneticWritten A B z J ε
    (∀ i j,chartB A z (T i) (T j)=normDFrame i j) →
    0<ε*J.det →
    (a • eAxis 0=N • n+∑ k,X k • E k) →
    S.det=rho ∧
    (fun i j=>chartB B z (e i) (e j)) =
      -(rho • horizontalVolumeMatrix (C *ᵥ Mag)) ∧
    (fun i j=>chartB Bdual z (e i) (e j)) =
      rho • horizontalVolumeMatrix (C *ᵥ Elec) := by
  intro E T J S rho Bdual Elec Mag ortho orient split
  have os (i j : Ix3) : E j i.succ=C i j := by
    let read := axisRead i.succ
    change read (∑ k : Ix3,C k j • e k)=_
    rw [map_sum]
    have point (k : Ix3) : read (C k j • e k)=(1 : Matrix Ix3 Ix3 ℝ) i k*C k j := by
      rw [map_smul]
      change C k j*e k i.succ=_
      rw [axes,mul_comm]
    simp_rw [point]
    change ((1 : Matrix Ix3 Ix3 ℝ)*C) i j=C i j
    rw [Matrix.one_mul]
  have detC : 0<ε*C.det :=
    c30rTod5_the_same_future_normal_frame_sign_is_the_sign_of_its_own_physical_screen_coframe
      n E C a N X ε ap Np os split orient
  have inS : IsUnit S.det := by
    rw [show S=C⁻¹ from rfl,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact hC.inv
  have CS : C*S=1 := Matrix.mul_nonsing_inv C hC
  have invSC : S⁻¹=C := by
    have SC : S*C=1 := Matrix.nonsing_inv_mul C hC
    calc
      _ = S⁻¹*(S*C) := by rw [SC,Matrix.mul_one]
      _ = (S⁻¹*S)*C := by rw [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul S inS,Matrix.one_mul]
  have isH : h=S.transpose*S := by
    calc
      _ = (C*S).transpose*h*(C*S) := by rw [CS,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
      _ = S.transpose*(C.transpose*h*C)*S := by
        simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = _ := by rw [gh,Matrix.mul_one]
  have sq : Real.sqrt h.det=|S.det| := by
    rw [isH,Matrix.det_mul,Matrix.det_transpose,←pow_two,Real.sqrt_sq_eq_abs]
  have dr : S.det=rho := by
    change S.det=ε*Real.sqrt h.det
    rw [sq]
    rcases eps with ep|ep
    · rw [ep,one_mul] at detC
      have e : 0<S.det := by
        rw [show S=C⁻¹ from rfl,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
        exact inv_pos.mpr detC
      rw [ep,one_mul,abs_of_pos e]
    · rw [ep,neg_one_mul,neg_pos] at detC
      have e : S.det<0 := by
        rw [show S=C⁻¹ from rfl,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
        exact inv_lt_zero.mpr detC
      rw [ep,abs_of_neg e,neg_one_mul,neg_neg]
  have met : ηLorentzFour=J.transpose*A z*J := by
    rw [actualHorizontal_eta_same_frame_metric]
    simpa only [J,Matrix.transpose_transpose,normFramePullMat] using
      (norm_frame_gram_from_actual_ortho A z T ortho).symm
  let B0 : (Matrix Ix3 Ix3 ℝ) := Matrix.of (fun i j=>chartB B z (e i) (e j))
  let D0 : (Matrix Ix3 Ix3 ℝ) := Matrix.of (fun i j=>chartB Bdual z (e i) (e j))
  have boxF : C.transpose*B0*C= -horizontalVolumeMatrix Mag := by
    ext i j
    have c := (actualNormalFrame_reads_spatial_Maxwell (A z) (B z) J ε eps det orient met alt i j).1
    change (J.transpose*B z*J) i.succ j.succ= -horizontalVolumeMatrix Mag i j at c
    have read := norm_frame_pull_reads_actual_cov B z T i.succ j.succ
    change (J.transpose*B z*J) i.succ j.succ=chartB B z (E i) (E j) at read
    have geom : chartB B z (E i) (E j)= -horizontalVolumeMatrix Mag i j := read.symm.trans c
    exact (c30rTod5_same_raw_spatial_pair_in_changed_screen_basis B z e C i j).symm.trans geom
  have boxD : C.transpose*D0*C=horizontalVolumeMatrix Elec := by
    ext i j
    have c := (actualNormalFrame_reads_spatial_Maxwell (A z) (B z) J ε eps det orient met alt i j).2
    change (J.transpose*Bdual z*J) i.succ j.succ=horizontalVolumeMatrix Elec i j at c
    have read := norm_frame_pull_reads_actual_cov Bdual z T i.succ j.succ
    change (J.transpose*Bdual z*J) i.succ j.succ=chartB Bdual z (E i) (E j) at read
    have geom : chartB Bdual z (E i) (E j)=horizontalVolumeMatrix Elec i j := read.symm.trans c
    exact (c30rTod5_same_raw_spatial_pair_in_changed_screen_basis Bdual z e C i j).symm.trans geom
  have old (P : (Matrix Ix3 Ix3 ℝ)) : P=S.transpose*(C.transpose*P*C)*S := by
    calc
      _ = (C*S).transpose*P*(C*S) := by rw [CS,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
      _ = _ := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
  have spec (u : V3) : S.transpose*horizontalVolumeMatrix u*S =
      rho • horizontalVolumeMatrix (C *ᵥ u) := by
    have back : S *ᵥ (S⁻¹ *ᵥ u)=u := by
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv S inS,Matrix.one_mulVec]
    have read := horizontalCurvature_volume_natural S (S⁻¹ *ᵥ u)
    rw [back,dr,invSC] at read
    exact read
  refine ⟨dr,?_,?_⟩
  · change B0=_
    rw [old B0,boxF,Matrix.mul_neg,Matrix.neg_mul,spec]
  · change D0=_
    rw [old D0,boxD,spec]

#print axioms c30rTod5_the_same_native_oriented_tetrad_reads_both_physical_cyclic_densities
end
end EMClassification.Tod4
