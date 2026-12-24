import TOD6_HORIZON_FULL_HORIZONTAL_PHYSICAL_FLUX_R2
import NULL_AREA_GRADIENT_READ

open Set Function
open scoped BigOperators
namespace EMClassification
noncomputable section

def horizonHorizontalCovector (a : SpaceModel) : SpaceTimeModel →L[ℝ] ℝ :=
  ∑ i : Fin 3, a i • axisRead i.succ

theorem horizon_horizontal_covector_read (a : SpaceModel) (v : SpaceTimeModel) :
    horizonHorizontalCovector a v = ∑ i : Fin 3, a i * v i.succ := by
  simp only [horizonHorizontalCovector,sum_apply,smul_apply,
    smul_eq_mul,axisRead,PiLp.proj_apply]

theorem horizon_horizontal_covector_axis_read (a : SpaceModel) :
    horizonHorizontalCovector a (eAxis 0) = 0 ∧
      ∀ i : Fin 3, horizonHorizontalCovector a (eAxis i.succ) = a i := by
  constructor
  · rw [horizon_horizontal_covector_read]
    simp [eAxis,Fin.succ_ne_zero]
  · intro i
    rw [horizon_horizontal_covector_read]
    simp [eAxis,Fin.succ_inj]

theorem horizon_horizontal_covector_ne_zero {a : SpaceModel} (ha : a ≠ 0) :
    horizonHorizontalCovector a ≠ 0 := by
  intro h
  apply ha
  ext i
  rw [← (horizon_horizontal_covector_axis_read a).2 i,h,zero_apply]
  rfl

theorem horizon_actual_horizontal_symbol_gradient_read
    (G : Cov2) (x : SpaceModel) (t : ℝ) (a : SpaceModel)
    (hG : IsUnit (G (fluxBoxFrame 1 (by norm_num) (t,x))).det) :
    let z := fluxBoxFrame 1 (by norm_num) (t,x)
    let V := chartGradient G (horizonHorizontalCovector a) z
    (∑ i : Fin 3, (∑ j : Fin 3, horizonPhysicalGraphA G x i t j*a j)*a i) =
      chartVolumeDensity G z * chartB G z V V := by
  dsimp only
  let z := fluxBoxFrame 1 (by norm_num) (t,x)
  let ell := horizonHorizontalCovector a
  let V := chartGradient G ell z
  have hP (i : Ix4) : chartPartial ell z i = ell (eAxis i) := by rw [chartPartial,ell.fderiv]
  have hv (j : Fin 3) : V j.succ = ∑ i : Fin 3, ((G z)⁻¹) j.succ i.succ*a i := by
    change (((G z)⁻¹).mulVec (fun k => chartPartial ell z k)) j.succ = _
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hP,(horizon_horizontal_covector_axis_read a).1,mul_zero,zero_add]
    apply Finset.sum_congr rfl
    intro i _
    rw [hP,(horizon_horizontal_covector_axis_read a).2]
  change _ = chartVolumeDensity G z * chartB G z V V
  rw [chartGradient_pair _ _ _ _ hG,ell.fderiv,horizon_horizontal_covector_read]
  simp_rw [hv,horizonPhysicalGraphA,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring)

end
end EMClassification
#print axioms EMClassification.horizon_horizontal_covector_axis_read
#print axioms EMClassification.horizon_horizontal_covector_ne_zero
#print axioms EMClassification.horizon_actual_horizontal_symbol_gradient_read