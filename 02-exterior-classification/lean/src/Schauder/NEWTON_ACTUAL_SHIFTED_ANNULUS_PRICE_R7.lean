import TOD4_SCHAUDER_NEWTON_ACTUAL_FAR_COMMON_REGION_R5
import TOD4_SCHAUDER_NEWTON_ACTUAL_HALFOPEN_CANCELLATION

/-! Estimate the actual shifted-annulus disagreement in the
compensated Newton comparison. The first shell has thickness
comparable to s; the second costs s/(R−s). -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNewton_shifted_annulus_absolute_price
    (f : SpaceModel→ℝ) (hf : Continuous f) (d : SpaceModel) (R α C B : ℝ)
    (hd : d≠0) (hR : 2*‖d‖<R) (hα : 0≤α) (hC : 0≤C) (hB : 0≤B)
    (hNear : ∀ y,|f y|≤C*(‖y‖+‖d‖)^α) (hGlobal : ∀ y,|f y|≤B) (i j : Ix3) :
    let s := ‖d‖
    let S := graphNewtonCenteredOpenClosedAnnulus 0 (2*s) R \
      graphNewtonCenteredOpenClosedAnnulus d (2*s) R
    let A := 4*graphNewtonScale
    IntegrableOn (fun y=>graphNewtonHessian y i j*f y) S ∧
      (∫ y in S,|graphNewtonHessian y i j*f y|)≤
        A*C*(4*s)^α*(4*Real.pi*Real.log 3)+A*B*((4*Real.pi)*(2*s/(R-s))) := by
  let s := ‖d‖
  let S := graphNewtonCenteredOpenClosedAnnulus 0 (2*s) R \
    graphNewtonCenteredOpenClosedAnnulus d (2*s) R
  let A := 4*graphNewtonScale
  let F := fun y=>graphNewtonHessian y i j*f y
  let U := graphNewtonAnnulus s (3*s)
  let W := graphNewtonAnnulus (R-s) (R+s)
  let G := fun y=>A*C*(4*s)^α*graphNewtonShellPrice s (3*s) y+
    A*B*graphNewtonShellPrice (R-s) (R+s) y
  have hs : 0<s := norm_pos_iff.mpr hd
  have hr : s<R := by linarith only [hs,hR]
  have ha : 0≤A := by unfold A graphNewtonScale; positivity
  have IS : MeasurableSet S :=
    (graphNewtonCenteredOpenClosedAnnulus_measurable _ _ _).diff
      (graphNewtonCenteredOpenClosedAnnulus_measurable _ _ _)
  have iU := actualNewton_inner_shift_annulus_price s hs
  have iW := actualNewton_shell_rpow_integral (R-s) (R+s) (by linarith only [hr]) (by linarith only [hs])
  have iG : Integrable G := (iU.1.const_mul _).add (iW.1.const_mul _)
  have mF : Measurable F := (actualNewton_Hessian_slot_measurable i j).mul hf.measurable
  have nG (y : SpaceModel) : 0≤G y := by
    have a : 0≤graphNewtonShellPrice s (3*s) y :=
      indicator_nonneg (fun z _=>Real.rpow_nonneg (norm_nonneg z) _) _
    have b : 0≤graphNewtonShellPrice (R-s) (R+s) y :=
      indicator_nonneg (fun z _=>Real.rpow_nonneg (norm_nonneg z) _) _
    exact add_nonneg (mul_nonneg (by positivity) a) (mul_nonneg (mul_nonneg ha hB) b)
  have p (y : SpaceModel) (hy : y∈S) : |F y|≤G y := by
    have hz : 0<‖y‖ := by
      have h := hy.1.1
      change 2*s<‖y-(0:SpaceModel)‖ at h
      rw [sub_zero] at h
      linarith only [h,hs]
    have hK := actualNewton_hessian_size y i j (norm_pos_iff.mp hz)
    rw [actualNewton_q_rpow_length,show (2:ℝ)*(-(3/2):ℝ)= -3 by norm_num] at hK
    have L := actualNewton_shifted_truncation_sdiff_two_shells (0:SpaceModel) d y (2*s) R s
      (by simp [s]) hy.1 hy.2
    rw [sub_zero,show 2*s-s=s by ring,show 2*s+s=3*s by ring] at L
    rcases L with l|l
    · have l₀ : y∈U := l
      have M := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity : 0≤‖y‖+s) (show ‖y‖+s≤4*s by linarith only [l₀.2]) hα) hC
      have D := (hNear y).trans M
      have h₁ : |F y|≤A*C*(4*s)^α*graphNewtonShellPrice s (3*s) y := by
        unfold F graphNewtonShellPrice
        rw [indicator_of_mem l₀,abs_mul]
        exact (mul_le_mul hK D (abs_nonneg _) (by positivity : 0≤A*‖y‖^(-3:ℝ))).trans_eq (by ring)
      exact h₁.trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha hB)
        (indicator_nonneg (fun z _=>Real.rpow_nonneg (norm_nonneg z) _) _)))
    · have l₀ : y∈W := l
      have h₂ : |F y|≤A*B*graphNewtonShellPrice (R-s) (R+s) y := by
        unfold F graphNewtonShellPrice
        rw [indicator_of_mem l₀,abs_mul]
        exact (mul_le_mul hK (hGlobal y) (abs_nonneg _) (by positivity : 0≤A*‖y‖^(-3:ℝ))).trans_eq (by ring)
      exact h₂.trans (le_add_of_nonneg_left (mul_nonneg (by positivity : 0≤A*C*(4*s)^α)
        (indicator_nonneg (fun z _=>Real.rpow_nonneg (norm_nonneg z) _) _)))
  have D : ∀ᵐ y ∂(volume : Measure SpaceModel).restrict S,|F y|≤G y :=
    (ae_restrict_mem IS).mono (fun y hy=>p y hy)
  have iF : IntegrableOn F S := iG.integrableOn.mono' mF.aestronglyMeasurable
    (D.mono (fun _ h=>by simpa only [Real.norm_eq_abs] using h))
  refine ⟨iF,?_⟩
  have J := integral_mono_ae iF.abs iG.integrableOn D
  have T' : (∫ y in S,G y)≤∫ y in Set.univ,G y :=
    setIntegral_mono_set iG.integrableOn (Eventually.of_forall nG)
      (Eventually.of_forall (fun y (_ : y∈S)=>mem_univ y))
  have T : (∫ y in S,G y)≤∫ y,G y := by simpa only [setIntegral_univ] using T'
  have Cg : (∫ y,G y)≤A*C*(4*s)^α*(4*Real.pi*Real.log 3)+
      A*B*((4*Real.pi)*(2*s/(R-s))) := by
    unfold G
    rw [integral_add (iU.1.const_mul _) (iW.1.const_mul _),integral_const_mul,integral_const_mul,iU.2]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (actualNewton_shell_uniform_shift_price R s hs.le hr)
      (mul_nonneg ha hB))
  exact J.trans (T.trans Cg)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_shifted_annulus_absolute_price