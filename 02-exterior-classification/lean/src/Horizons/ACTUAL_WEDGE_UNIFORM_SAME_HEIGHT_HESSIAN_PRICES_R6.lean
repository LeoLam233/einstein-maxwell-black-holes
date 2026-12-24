import TOD6_HORIZON_ACTUAL_WEDGE_GRAPH_ROW_NORMS
import TOD6_HORIZON_ACTUAL_WEDGE_GAP_HESSIAN_SAME_FIELDS_R3

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Physical two-height Hessian prices from one true local bilinear
connection bound and its time-direction modulus. The constants use
only the common affine chart, the same two Lipschitz constants, and
the bounds of the same original physical Christoffel field. -/
theorem horizon_true_wedge_uniform_common_height_hessian_prices
    (G : Cov2) (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) (p q : SpaceModel → ℝ)
    (KPlus KMinus : NNReal) (hLipPlus : LipschitzWith KPlus p) (hLipMinus : LipschitzWith KMinus q)
    (U : Set SpaceModel) (hU : IsOpen U)
    (hp : ContDiffOn ℝ (1+1) p U) (hq : ContDiffOn ℝ (1+1) q U)
    (tg : ∀ x ∈ U, ∀ h ∈ ({p,q}:Set (SpaceModel → ℝ)), ∀ a b,
      normWedgeConormal L h x (immersionSecond G (normWedgeGraph L h) x a b) = 0)
    (M : NNReal)
    (hΓ : ∀ x ∈ U, ∀ h ∈ ({p,q}:Set (SpaceModel → ℝ)),
      ‖chartGamma G (normWedgeGraph L h x)‖ ≤ M)
    (hΓgap : ∀ x ∈ U,
      ‖chartGamma G (normWedgeGraph L p x)-chartGamma G (normWedgeGraph L q x)‖ ≤
        (M:ℝ)*|p x-q x|) :
    ∃ C : NNReal, ∀ x ∈ U,
      (∀ h ∈ ({p,q}:Set (SpaceModel → ℝ)), ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C) ∧
      ‖fderiv ℝ (fderiv ℝ (p-q)) x‖ ≤ (C:ℝ)*(|p x-q x|+‖fderiv ℝ p x-fderiv ℝ q x‖) := by
  let K : ℝ := max KPlus KMinus
  let D : ℝ := max (M:ℝ) (max (‖L.toContinuousLinearMap‖*(K+1))
    (‖L.symm.toContinuousLinearMap‖*(K+1)))
  have hK : 0 ≤ K := KPlus.property.trans (le_max_left ..)
  have hD : 0 ≤ D := M.property.trans (le_max_left ..)
  have hL (h : SpaceModel → ℝ) (hh : h ∈ ({p,q}:Set (SpaceModel → ℝ))) (x : SpaceModel) :
      ‖fderiv ℝ h x‖ ≤ K := by
    rcases (show h = p ∨ h = q from by simpa only [mem_insert_iff,mem_singleton_iff] using hh)
      with rfl|rfl
    · exact (norm_fderiv_le_of_lipschitz ℝ hLipPlus).trans (le_max_left ..)
    · exact (norm_fderiv_le_of_lipschitz ℝ hLipMinus).trans (le_max_right ..)
  have hTnorm : ‖L.toContinuousLinearMap‖*(K+1) ≤ D :=
    (le_max_left ..).trans (le_max_right ..)
  have hNnorm : ‖L.symm.toContinuousLinearMap‖*(K+1) ≤ D :=
    (le_max_right ..).trans (le_max_right ..)
  have hTsmall : ‖L.toContinuousLinearMap‖ ≤ D := by
    refine le_trans ?_ hTnorm
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ K+1 by linarith) (norm_nonneg _)
  have hNsmall : ‖L.symm.toContinuousLinearMap‖ ≤ D := by
    refine le_trans ?_ hNnorm
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ K+1 by linarith) (norm_nonneg _)
  let C : NNReal := ⟨4*D^4,by positivity⟩
  refine ⟨C,?_⟩
  intro x hx
  let T := fun h => normWedgeTangentMap L (fderiv ℝ h x)
  let N := fun h => normWedgeConormalMap L (fderiv ℝ h x)
  let Γ := fun h => chartGamma G (normWedgeGraph L h x)
  have hSize (h) (hh : h ∈ ({p,q}:Set (SpaceModel → ℝ))) :
      ‖Γ h‖ ≤ D ∧ ‖T h‖ ≤ D ∧ ‖N h‖ ≤ D := by
    have s := horizon_true_wedge_graph_row_norms_and_slopes L (fderiv ℝ h x) (fderiv ℝ h x)
    have hl : ‖fderiv ℝ h x‖+1 ≤ K+1 := by linarith only [hL h hh x]
    exact ⟨(hΓ x hx h hh).trans (le_max_left ..),
      s.1.trans ((mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans hTnorm),
      s.2.1.trans ((mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans hNnorm)⟩
  have hD₀ : ‖fderiv ℝ p x-fderiv ℝ q x‖ ≤ |p x-q x|+‖fderiv ℝ p x-fderiv ℝ q x‖ :=
    le_add_of_nonneg_left (abs_nonneg _)
  have hD₁ : |p x-q x| ≤ |p x-q x|+‖fderiv ℝ p x-fderiv ℝ q x‖ :=
    le_add_of_nonneg_right (norm_nonneg _)
  refine ⟨?_,?_⟩
  · intro h hh
    have hC2 : ContDiffAt ℝ (1+1) h x := by
      rcases (show h = p ∨ h = q from by simpa only [mem_insert_iff,mem_singleton_iff] using hh)
        with rfl|rfl
      · exact (hp x hx).contDiffAt (hU.mem_nhds hx)
      · exact (hq x hx).contDiffAt (hU.mem_nhds hx)
    obtain ⟨hΓS,hTS,hNS⟩ := hSize h hh
    apply ContinuousLinearMap.opNorm_le_bound _ C.property
    intro a
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg C.property (norm_nonneg a))
    intro c
    rw [norm_wedge_actual_hessian_from_totally_geodesic G L h x a c hC2 (tg x hx h hh a c)]
    rw [norm_neg]
    apply (norm_wedge_four_linear_price (N h) (Γ h) (T h) (T h) a c).trans
    calc
      _ ≤ D*D*D*D*‖a‖*‖c‖ := by gcongr
      _ ≤ (C:ℝ)*‖a‖*‖c‖ := by
        have hD4 : D^4 ≤ 4*D^4 := by nlinarith only [pow_nonneg hD 4]
        calc
          D*D*D*D*‖a‖*‖c‖ = D^4*‖a‖*‖c‖ := by ring
          _ ≤ (4*D^4)*‖a‖*‖c‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hD4 (norm_nonneg _)) (norm_nonneg _)
  · let α := |p x-q x|+‖fderiv ℝ p x-fderiv ℝ q x‖
    have hα : 0 ≤ α := add_nonneg (abs_nonneg _) (norm_nonneg _)
    have hRow := horizon_true_wedge_graph_row_norms_and_slopes L (fderiv ℝ p x) (fderiv ℝ q x)
    have hTgap : ‖T p-T q‖ ≤ D*α := hRow.2.2.1.trans (mul_le_mul hTsmall hD₀ (norm_nonneg _) hD)
    have hNgap : ‖N p-N q‖ ≤ D*α := hRow.2.2.2.trans (mul_le_mul hNsmall hD₀ (norm_nonneg _) hD)
    have hGgap : ‖Γ p-Γ q‖ ≤ D*α := (hΓgap x hx).trans (mul_le_mul (le_max_left ..) hD₁ (abs_nonneg _) hD)
    rw [horizon_true_wedge_difference_hessian_same_height_fields p q U hU hx hp hq]
    exact norm_wedge_actual_two_sheet_gap_control G L p q x
      ((hp x hx).contDiffAt (hU.mem_nhds hx)) ((hq x hx).contDiffAt (hU.mem_nhds hx))
      (tg x hx) D hD Γ (fun _ => rfl) T (fun _ => rfl) N (fun _ => rfl) hSize ⟨hGgap,hTgap,hNgap⟩

end
end EMClassification
#print axioms EMClassification.horizon_true_wedge_uniform_common_height_hessian_prices
