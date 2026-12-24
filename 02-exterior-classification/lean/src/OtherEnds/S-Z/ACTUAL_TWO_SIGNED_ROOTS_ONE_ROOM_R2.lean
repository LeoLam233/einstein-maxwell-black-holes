import TOD6_OTHER_END_ACTUAL_SMOOTH_SIGNED_ROOT_ROOM_R2
open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Two actual smooth constraints with exact signs in a germ give one
centered physical room, not two unrelated vertical windows. -/
theorem other_end_actual_two_signed_roots_share_one_original_room
    (D : Set (LabelPlane × ℝ)) (f g : LabelPlane × ℝ → ℝ)
    (hf : f (0,0) = 0) (hg : g (0,0) = 0)
    (hF : ContDiffAt ℝ ∞ f (0,0)) (hG : ContDiffAt ℝ ∞ g (0,0))
    (hFD : ∀ᶠ q in 𝓝 ((0:LabelPlane),(0:ℝ)), DifferentiableAt ℝ f q)
    (hGD : ∀ᶠ q in 𝓝 ((0:LabelPlane),(0:ℝ)), DifferentiableAt ℝ g q)
    (hfP : 0 < fderiv ℝ f (0,0) (0,1)) (hgP : 0 < fderiv ℝ g (0,0) (0,1))
    (hSign : ∀ᶠ q in 𝓝 ((0:LabelPlane),(0:ℝ)), q ∈ D ↔ 0 < f q ∧ 0 < g q) :
    ∃ s t : LabelPlane → ℝ, s 0 = 0 ∧ t 0 = 0 ∧
      ContDiffAt ℝ ∞ s 0 ∧ ContDiffAt ℝ ∞ t 0 ∧
      (∀ w : LabelPlane, fderiv ℝ s 0 w = -fderiv ℝ f (0,0) (w,0) / fderiv ℝ f (0,0) (0,1)) ∧
      (∀ w : LabelPlane, fderiv ℝ t 0 w = -fderiv ℝ g (0,0) (w,0) / fderiv ℝ g (0,0) (0,1)) ∧
      ∃ r > 0, ∃ ρ > 0, ∀ y ∈ ball 0 r,
        (s y ∈ Ioo (-ρ) ρ ∧ f (y,s y) = 0) ∧
        (t y ∈ Ioo (-ρ) ρ ∧ g (y,t y) = 0) ∧
        StrictMonoOn (fun z => f (y,z)) (Ioo (-ρ) ρ) ∧
        StrictMonoOn (fun z => g (y,z)) (Ioo (-ρ) ρ) ∧
        (∀ z ∈ Ioo (-ρ) ρ, (y,z) ∈ D ↔ 0 < f (y,z) ∧ 0 < g (y,z)) := by
  obtain ⟨s,hs,hSC,hSs,Rs,hRs,hS⟩ := other_end_actual_signed_smooth_constraint_writes_root_room f hf hF hFD hfP
  obtain ⟨t,ht,hTC,hTs,Rt,hRt,hT⟩ := other_end_actual_signed_smooth_constraint_writes_root_room g hg hG hGD hgP
  obtain ⟨R,hR,hB⟩ := Metric.mem_nhds_iff.mp hSign
  let ρ := min (R/2) (min Rs Rt)
  have hρ : 0 < ρ := lt_min (half_pos hR) (lt_min hRs hRt)
  have hρR : ρ ≤ R/2 := min_le_left _ _
  have hρS : ρ ≤ Rs := (min_le_right _ _).trans (min_le_left _ _)
  have hρT : ρ ≤ Rt := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨rs,hrs,hS'⟩ := hS ρ ⟨hρ,hρS⟩
  obtain ⟨rt,hrt,hT'⟩ := hT ρ ⟨hρ,hρT⟩
  let r := min R (min rs rt)
  have hr : 0 < r := lt_min hR (lt_min hrs hrt)
  refine ⟨s,t,hs,ht,hSC,hTC,hSs,hTs,r,hr,ρ,hρ,?_⟩
  intro y hy
  have hY : dist y 0 < r := hy
  obtain ⟨hsM,hs0,hSM⟩ := hS' y (hY.trans_le ((min_le_right R _).trans (min_le_left rs rt)))
  obtain ⟨htM,ht0,hTM⟩ := hT' y (hY.trans_le ((min_le_right R _).trans (min_le_right rs rt)))
  refine ⟨⟨hsM,hs0⟩,⟨htM,ht0⟩,hSM,hTM,?_⟩
  intro z hz
  apply hB
  change max (dist y 0) (dist z 0) < R
  refine max_lt_iff.mpr ⟨hY.trans_le (min_le_left R _),?_⟩
  rw [Real.dist_eq,sub_zero,abs_lt]
  exact ⟨by linarith only [hz.1,hρR,hR],by linarith only [hz.2,hρR,hR]⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_two_signed_roots_share_one_original_room
