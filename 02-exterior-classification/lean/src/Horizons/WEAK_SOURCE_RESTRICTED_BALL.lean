import TOD6_HORIZON_WEAK_SOURCE_ACCEPTS_LIPSCHITZ
import TOD6_HORIZON_RESTRICT_SAME_BASE_FLUX

open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
namespace EMClassification
noncomputable section

theorem horizon_weak_source_accepts_lipschitz_from_restricted_ball
    {ι : Type*} [Fintype ι] (e : ι → SpaceModel)
    (q : ι → SpaceModel → ℝ) (g : SpaceModel → ℝ) {r R : ℝ} (hr : r < R)
    (hq : ∀ i, IntegrableOn (q i) (closedBall (0:SpaceModel) R) volume)
    (hg : IntegrableOn g (closedBall (0:SpaceModel) R) volume)
    (hWeak : ∀ φ : SpaceModel → ℝ, ContDiff ℝ ∞ φ →
      (∀ x, 0 ≤ φ x) → tsupport φ ⊆ ball (0:SpaceModel) R →
      0 ≤ ∫ x in closedBall (0:SpaceModel) R,
        (∑ i, q i x * fderiv ℝ φ x (e i))+g x*φ x) :
    ∀ (u : SpaceModel → ℝ) (L : NNReal), LipschitzWith L u → (∀ x, 0 ≤ u x) →
      tsupport u ⊆ closedBall (0:SpaceModel) r →
      0 ≤ ∫ x, (∑ i, q i x * fderiv ℝ u x (e i))+g x*u x := by
  classical
  let K := closedBall (0:SpaceModel) R
  have hK : MeasurableSet K := measurableSet_closedBall
  let q' := fun i => K.indicator (q i)
  let g' := K.indicator g
  have hq' (i : ι) : Integrable (q' i) volume := (integrable_indicator_iff hK).mpr (hq i)
  have hg' : Integrable g' volume := (integrable_indicator_iff hK).mpr hg
  have hInt (f : SpaceModel → ℝ) :
      (∫ x, (∑ i, q' i x*fderiv ℝ f x (e i))+g' x*f x) =
      ∫ x in K, (∑ i, q i x*fderiv ℝ f x (e i))+g x*f x := by
    rw [← integral_indicator hK]
    congr 1
    funext x
    by_cases hx : x ∈ K <;> simp [q',g',hx]
  have h' : ∀ φ : SpaceModel → ℝ, ContDiff ℝ ∞ φ →
      (∀ x, 0 ≤ φ x) → tsupport φ ⊆ ball (0:SpaceModel) R →
      0 ≤ ∫ x, (∑ i, q' i x*fderiv ℝ φ x (e i))+g' x*φ x := by
    intro f hf hp hs
    rw [hInt]
    exact hWeak f hf hp hs
  intro u L hL hPos hS
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:SpaceModel) r).exists_bound_of_continuousOn
    hL.continuous.continuousOn
  have hOut (x : SpaceModel) (hx : r < ‖x‖) : u x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx.not_ge (by
      simpa only [mem_closedBall,dist_zero_right] using hS h))
  have hUB (x : SpaceModel) : |u x| ≤ max B 0 := by
    by_cases hx : x ∈ closedBall (0:SpaceModel) r
    · exact (by simpa only [Real.norm_eq_abs] using hB x hx : |u x| ≤ B).trans (le_max_left _ _)
    · have hN : r < ‖x‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using hx
      rw [hOut x hN,abs_zero]
      exact le_max_right _ _
  have h := horizon_weak_divergence_source_accepts_lipschitz e q' hq' g' hg' 0 hr h' u L
    (max B 0) hL hUB hPos (fun x hx => hOut x (by simpa only [sub_zero] using hx))
  have hSame :
      (fun x => (∑ i, q' i x*fderiv ℝ u x (e i))+g' x*u x) =
      (fun x => (∑ i, q i x*fderiv ℝ u x (e i))+g x*u x) := by
    funext x
    by_cases hx : x ∈ K
    · simp [q',g',hx]
    · have hN : x ∉ tsupport u := fun h => hx ((closedBall_subset_closedBall hr.le) (hS h))
      have hZ : u x = 0 := image_eq_zero_of_notMem_tsupport hN
      have hD : fderiv ℝ u x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hN (tsupport_fderiv_subset ℝ h))
      simp [hZ,hD]
  exact h.trans_eq (congrArg (fun f : SpaceModel → ℝ => ∫ x, f x) hSame)

end
end EMClassification
#print axioms EMClassification.horizon_weak_source_accepts_lipschitz_from_restricted_ball
