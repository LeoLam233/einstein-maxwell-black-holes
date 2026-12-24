import C30RSeatSpin.OriginalPhysicalTheSameSignedStationaryClockGivesTheVerySameAbsoluteNativeAngleAndPaysTheOtherActualReferenceClock

/-! The mixed observer scalar is intrinsic even when the original
stationary generator is spacelike. Three genuine conormal pressures
in one fixed stationary atlas polarize it. No continuity of the
choice of centred chart or differentiability of a moving graph
enters this scalar identity. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

theorem c30rTod2_the_same_two_true_clock_observers_have_their_exact_pairing_from_the_actual_zero_fixed_and_opposite_signed_conormals
    (G : Cov2) (z : SpaceTimeModel) (α θ : SpaceTimeModel→ℝ)
    (a : DifferentiableAt ℝ α z) (t : DifferentiableAt ℝ θ z)
    (d : IsUnit (G z).det) (sym : (G z).transpose=G z)
    (p : 0<graphActualClockSquare G α z) (q : 0<graphActualClockSquare G θ z) :
    let χ := fun x=>2*α x-θ x
    let P := graphActualClockSquare G α z
    let Q := graphActualClockSquare G θ z
    let R := graphActualClockSquare G χ z
    chartB G z (graphActualTemporalObserver G α z) (graphActualTemporalObserver G θ z)=
      ((R-4*P-Q)/4)/(Real.sqrt P*Real.sqrt Q) := by
  intro χ P Q R
  let W : Cov2 := fun x=>(G x)⁻¹
  let b := chartB W z
  let C (f : SpaceTimeModel→ℝ) : SpaceTimeModel := WithLp.toLp 2 (graphActualClockCovector f z)
  let A := C α
  let B := C θ
  have sy : (W z).transpose=W z := by
    dsimp only [W]
    rw [Matrix.transpose_nonsing_inv,sym]
  have swap (u v : SpaceTimeModel) : b u v=b v u :=
    c30rLead14_written_symm_of_same_matrix W z u v
      (fun i j=>(congrArg (fun X : Matrix Ix4 Ix4 ℝ=>X i j) sy).symm)
  have pr (f : SpaceTimeModel→ℝ) :
      graphActualClockSquare G f z= -b (C f) (C f) := by
    change graphActualClockSquare G f z= -chartB W z _ _
    rw [chartB_eval]
    unfold graphActualClockSquare graphActualClockGradient
    apply congrArg Neg.neg
    refine Finset.sum_congr rfl (fun i _=>?_ )
    change graphActualClockCovector f z i *
      (∑ j : Ix4, (G z)⁻¹ i j * graphActualClockCovector f z j) =
        ∑ j : Ix4, (G z)⁻¹ i j * (graphActualClockCovector f z i * graphActualClockCovector f z j)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _=>?_ )
    ring
  have ch : C χ=(2:ℝ)•A-B := by
    ext i
    change fderiv ℝ ((fun x=>2*α x)-θ) z (eAxis i)=2*(fderiv ℝ α z (eAxis i))-fderiv ℝ θ z (eAxis i)
    rw [((a.hasFDerivAt.const_mul 2).sub t.hasFDerivAt).fderiv]
    rfl
  have form : R=4*P+Q+4*b B A := by
    change graphActualClockSquare G χ z=_
    rw [pr χ,ch,show P= -b A A from pr α,show Q= -b B B from pr θ]
    simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [swap A B]
    ring
  have fp : fderiv ℝ θ z (graphActualClockGradient G α z)=b B A := by
    conv_lhs => rw [←sum_smul_eAxis (graphActualClockGradient G α z)]
    simp only [map_sum,map_smul,smul_eq_mul]
    change (∑ i : Ix4,graphActualClockGradient G α z i*B i)=chartB W z B A
    rw [chartB_eval]
    unfold graphActualClockGradient
    refine Finset.sum_congr rfl (fun i _=>?_ )
    change (∑ j : Ix4, (G z)⁻¹ i j * graphActualClockCovector α z j) * graphActualClockCovector θ z i =
      ∑ j : Ix4, (G z)⁻¹ i j * (graphActualClockCovector θ z i * graphActualClockCovector α z j)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _=>?_ )
    ring
  have rd := c30rLead14_actual_clock_observer_pairs_with_the_original_clock G θ z
    (graphActualTemporalObserver G α z) d
  change chartB G z (graphActualTemporalObserver G α z) (graphActualTemporalObserver G θ z)=
    -Q^(-(1/2):ℝ)*fderiv ℝ θ z (graphActualTemporalObserver G α z) at rd
  rw [rd]
  change -Q^(-(1/2):ℝ)*fderiv ℝ θ z ((-P^(-(1/2):ℝ))•graphActualClockGradient G α z)=_
  rw [map_smul,smul_eq_mul,fp,Real.rpow_neg p.le,Real.rpow_neg q.le,←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow]
  rw [show (R-4*P-Q)/4=b B A by linarith only [form]]
  change -(Real.sqrt Q)⁻¹ * (-(Real.sqrt P)⁻¹ * b B A)=b B A/(Real.sqrt P*Real.sqrt Q)
  field_simp [(Real.sqrt_pos.mpr p).ne',(Real.sqrt_pos.mpr q).ne'] <;> ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_two_true_clock_observers_have_their_exact_pairing_from_the_actual_zero_fixed_and_opposite_signed_conormals
