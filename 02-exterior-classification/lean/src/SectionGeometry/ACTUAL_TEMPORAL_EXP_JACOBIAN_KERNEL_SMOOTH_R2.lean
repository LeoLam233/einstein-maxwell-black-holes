import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2
import GEODESIC_FIELD_R3
import TOD2_NORM_HARMONIC_ACTUAL_SMALL_INVERSE_POSITIVE_JACOBIAN_R2
import Mathlib.MeasureTheory.Function.Jacobian

open Set Filter Function Matrix
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

def actualS1ExpKernelJacobian (back : SpaceTimeModel→SpaceTimeModel→SpaceTimeModel)
    (z : GeodesicState) : SpaceTimeModel→L[ℝ]SpaceTimeModel :=
  (fderiv ℝ (Function.uncurry back) z).comp
    ((0:SpaceTimeModel→L[ℝ]SpaceTimeModel).prod (ContinuousLinearMap.id ℝ SpaceTimeModel))

theorem actualS1_exp_kernel_true_jacobian_is_original_partial
    (back : SpaceTimeModel→SpaceTimeModel→SpaceTimeModel) (z : GeodesicState)
    (D : DifferentiableAt ℝ (Function.uncurry back) z) :
    fderiv ℝ (back z.1) z.2=actualS1ExpKernelJacobian back z := by
  let L : SpaceTimeModel→L[ℝ]GeodesicState :=
    (0:SpaceTimeModel→L[ℝ]SpaceTimeModel).prod (ContinuousLinearMap.id ℝ SpaceTimeModel)
  have Q : HasFDerivAt (fun y : SpaceTimeModel=>(z.1,y)) L z.2 :=
    (hasFDerivAt_const (c:=z.1) z.2).prodMk (hasFDerivAt_id z.2)
  have R := D.hasFDerivAt.comp z.2 Q
  exact R.fderiv

/-- Smoothness of the actual inverse-exponential density uses its
physical partial Jacobian; no smoothing of the rough path value
takes place in these coefficients. -/
theorem actualS1_exp_kernel_true_jacobian_weight_is_joint_smooth
    (back : SpaceTimeModel→SpaceTimeModel→SpaceTimeModel) (U V : Set SpaceTimeModel)
    (Uo : IsOpen U) (Vo : IsOpen V)
    (B : ContDiffOn ℝ ∞ (Function.uncurry back) (U×ˢV))
    (D : ∀ z∈U×ˢV,(actualS1ExpKernelJacobian back z).det≠0)
    (ρ : GeodesicState→ℝ) (ρS : ContDiff ℝ ∞ ρ) :
    ContDiffOn ℝ ∞ (fun z : GeodesicState=>
      ρ (z.1,back z.1 z.2)*|(fderiv ℝ (back z.1) z.2).det|) (U×ˢV) := by
  let O := U×ˢV
  have Oo : IsOpen O := Uo.prod Vo
  let L : SpaceTimeModel→L[ℝ]GeodesicState :=
    (0:SpaceTimeModel→L[ℝ]SpaceTimeModel).prod (ContinuousLinearMap.id ℝ SpaceTimeModel)
  let J := actualS1ExpKernelJacobian back
  have JS : ContDiffOn ℝ ∞ J O := (L.precomp SpaceTimeModel).contDiff.comp_contDiffOn
    (B.fderiv_of_isOpen Oo (by simp))
  let M (z : GeodesicState) : Matrix Ix4 Ix4 ℝ := fun i j=>axisRead i (J z (eAxis j))
  have MS (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>M z i j) O :=
    (axisRead i).contDiff.comp_contDiffOn (JS.clm_apply contDiffOn_const)
  have DT : ContDiffOn ℝ ∞ (fun z=>(J z).det) O := by
    have R := actualMatrix_det_contDiffOn O M MS
    apply R.congr
    intro z _
    let e := PiLp.basisFun 2 ℝ Ix4
    have H : LinearMap.toMatrix e e (J z).toLinearMap=M z := by
      ext i j
      rw [LinearMap.toMatrix_apply,PiLp.basisFun_repr,norm_actual_cartesian_axes_basis]
      rfl
    rw [←H]
    exact (LinearMap.det_toMatrix e (J z).toLinearMap).symm
  have A : ContDiffOn ℝ ∞ (fun z=>|(J z).det|) O := by
    intro z Z
    have G := DT.contDiffAt (Oo.mem_nhds Z)
    by_cases S : 0<(J z).det
    · apply (G.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [G.continuousAt.eventually (Ioi_mem_nhds S)] with w W
      exact abs_of_pos W
    · have N : (J z).det<0 := lt_of_le_of_ne (le_of_not_gt S) (D z Z)
      apply (G.neg.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [G.continuousAt.eventually (Iio_mem_nhds N)] with w W
      exact abs_of_neg W
  have R : ContDiffOn ℝ ∞ (fun z : GeodesicState=>ρ (z.1,back z.1 z.2)) O :=
    ρS.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk B)
  apply (R.mul A).congr
  intro z Z
  have Q := actualS1_exp_kernel_true_jacobian_is_original_partial back z
    ((B.contDiffAt (Oo.mem_nhds Z)).differentiableAt (by simp))
  change ρ (z.1,back z.1 z.2)*|(fderiv ℝ (back z.1) z.2).det|=
    ρ (z.1,back z.1 z.2)*|(J z).det|
  rw [Q]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_exp_kernel_true_jacobian_is_original_partial
#print axioms EMClassification.Tod4.actualS1_exp_kernel_true_jacobian_weight_is_joint_smooth
