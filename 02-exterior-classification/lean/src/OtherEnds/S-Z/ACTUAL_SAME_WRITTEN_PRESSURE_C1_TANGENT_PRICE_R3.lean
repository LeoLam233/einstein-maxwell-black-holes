import TOD6_OTHER_END_ACTUAL_WRITTEN_PAIRING_C1_SAME_CONTINUED_SHEET
import TOD6_OTHER_END_ACTUAL_WRITTEN_PRESSURE_UNIFORM_TANGENT_PRICE
import TOD6_OTHER_END_ACTUAL_SAME_RAISED_CONORMAL_C1_R5
open Filter
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

/-- The native metric and row, together with the true conormal on the
same open germ, pay the pressure's C¹ regularity and all of its
tangent first derivatives in a single statement. -/
theorem other_end_actual_same_written_pressure_C1_and_tangent_price
    (h I : SpaceModel → Matrix Ix3 Ix3 ℝ)
    (f : SpaceModel → ℝ) (U : SpaceModel → SpaceModel) (x : SpaceModel)
    (hh : ∀ i j, ContDiffAt ℝ 1 (fun y => h y i j) x)
    (hI : ∀ i j, ContDiffAt ℝ 1 (fun y => I y i j) x)
    (hf : ContDiffAt ℝ 2 f x) (hU : ContDiffAt ℝ 1 U x)
    (hQ : 0 < ∑ i : Ix3, fderiv ℝ f x (endUnitAxis i) *
      ∑ j : Ix3, I x i j * fderiv ℝ f x (endUnitAxis j))
    (hCanon : ∀ᶠ y in 𝓝 x, 0 < otherEndWrittenConormalLength I f y ∧
      ∀ u, fderiv ℝ f y u = otherEndWrittenConormalLength I f y *
        endMatrixPair (h y) u (otherEndWrittenUnitConormal I f y))
    (A P V B D W : ℝ)
    (hb : ∀ i j, |h x i j| ≤ A) (hp : ∀ i : Ix3, |U x i| ≤ P)
    (hv : ‖otherEndWrittenUnitConormal I f x‖ ≤ V)
    (hDb : ∀ i j, ‖fderiv ℝ (fun y => h y i j) x‖ ≤ B*W)
    (hDu : ∀ i, ‖fderiv ℝ (fun y => U y i) x‖ ≤ D*W)
    (hDv : ∀ w, fderiv ℝ f x w = 0 →
      ‖fderiv ℝ (otherEndWrittenUnitConormal I f) x w‖ ≤ B*W*‖w‖) :
    ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I f U) x ∧
      ∀ w, fderiv ℝ f x w = 0 →
        |fderiv ℝ (otherEndWrittenInwardPairing I f U) x w| ≤
          (9*(B*P*V+A*D*V+A*P*B))*W*‖w‖ := by
  let N := otherEndWrittenUnitConormal I f
  have hN := other_end_actual_written_unit_conormal_C1_same_normal I f x hI hf hQ
  have hDiff := other_end_actual_written_pairing_C1_on_same_continued_sheet I f U x hI hf hU hQ
  refine ⟨hDiff,?_⟩
  intro w hw
  have hPair : (otherEndWrittenInwardPairing I f U) =ᶠ[𝓝 x]
      (fun y => endMatrixPair (h y) (U y) (N y)) := by
    filter_upwards [hCanon] with y hy
    simp only [otherEndWrittenInwardPairing]
    rw [← other_end_actual_conormal_length_same_three_slots,hy.2 (U y),
      mul_comm, mul_div_cancel_right₀ _ hy.1.ne']
  let hProj (j : Ix3) : SpaceModel →L[ℝ] ℝ := EuclideanSpace.proj j
  have hV (j : Ix3) : HasFDerivAt (fun y => N y j) ((hProj j).comp (fderiv ℝ N x)) x :=
    (hProj j).hasFDerivAt.comp x (hN.differentiableAt (by simp)).hasFDerivAt
  have hT (i : Ix3) : DifferentiableAt ℝ (fun y => U y i) x :=
    ((hProj i).differentiableAt).comp x (hU.differentiableAt (by simp))
  apply other_end_actual_written_pressure_first_price_from_same_tangent h I f U N x w hPair
    (hDiff.differentiableAt (by simp)) (fun i j => (hh i j).differentiableAt (by simp))
    hT (fun j => (hV j).differentiableAt) A P V B D W hb hp
  · intro j
    exact (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (N x) j : |N x j| ≤ ‖N x‖).trans hv
  · intro i j
    exact ((ContinuousLinearMap.le_opNorm _ w).trans
      (mul_le_mul_of_nonneg_right (hDb i j) (norm_nonneg _)))
  · intro i
    exact ((ContinuousLinearMap.le_opNorm _ w).trans
      (mul_le_mul_of_nonneg_right (hDu i) (norm_nonneg _)))
  · intro j
    rw [(hV j).fderiv]
    change |(fderiv ℝ N x w) j| ≤ _
    exact (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (fderiv ℝ N x w) j :
      |(fderiv ℝ N x w) j| ≤ ‖fderiv ℝ N x w‖).trans (hDv w hw)

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_written_pressure_C1_and_tangent_price
