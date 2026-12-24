import TOD6_OTHER_END_ACTUAL_AXIS_CAP_FIXED_NATIVE_PRODUCT
import TOD6_OTHER_END_ACTUAL_FIXED_PLANE_BLOCKS_DISKS_R2
open Set Filter Function Metric MeasureTheory
open scoped Topology ENNReal
namespace EMClassification
noncomputable section
variable {A : Type*}

/-- The finite physical plane budget and the original uniform disk
lifting together force eventual smallness of the *same* pairing.
The geometric premise only asks for disks on genuinely high-pairing
labels, and allows the atlas and radial thresholds to depend on the
one chosen nearby projection axis. -/
theorem other_end_actual_same_pairing_eventually_small_from_native_fixed_projection_and_disks
    (pos : A → SpaceModel) (f : A → ℝ) (a : ℝ)
    (Ω : ℝ → Set SpaceModel)
    (U : Set SpaceModel) (hU : IsOpen U) (hN : U.Nonempty)
    (hArea : ∀ e ∈ U, ∀ P : SpaceModel →L[ℝ] LabelPlane,
      (∀ v, ‖P v‖ ≤ ‖v‖) → (∀ v, P v = 0 ↔ v ∈ ℝ ∙ e) →
      ∃ R : ℝ, volume (P '' Ω R) < (⊤ : ENNReal))
    (hDisk : ∀ e ∈ U, ∀ (P : SpaceModel →L[ℝ] LabelPlane) (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel),
      (∀ z, P (E z) = z.1) → E (0,1) = e →
      ∀ R : ℝ, ∃ r > 0, ∃ s : ℝ,
        ∀ l : A, s < ‖pos l‖ → a ≤ f l → ball (P (pos l)) r ⊆ P '' Ω R) :
    ∃ R : ℝ, ∀ l : A, R < ‖pos l‖ → f l < a := by
  by_contra! h
  choose l hR hf using fun n : ℕ => h (n+1)
  let x := fun n : ℕ => pos (l n)
  have hx (n : ℕ) : x n ≠ 0 := by
    intro hn
    have hh := hR n
    change (n:ℝ)+1 < ‖x n‖ at hh
    rw [hn,norm_zero] at hh
    exact (not_lt_of_ge (show 0 ≤ (n:ℝ)+1 by positivity)) hh
  have hEsc : Tendsto (fun n => ‖x n‖) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro c
    obtain ⟨n₀,hn⟩ := exists_nat_gt c
    filter_upwards [eventually_ge_atTop n₀] with n hn'
    have h₁ : c < (n:ℝ) := hn.trans_le (by exact_mod_cast hn')
    exact h₁.le.trans ((le_add_of_nonneg_right zero_le_one).trans (hR n).le)
  obtain ⟨d,hd,σ,hσ,hS,hRad⟩ :=
    other_end_actual_escaping_labels_have_radial_limit_subsequence x hx hEsc
  have hd' : d ≠ 0 := by
    intro he
    rw [he,norm_zero] at hd
    norm_num at hd
  obtain ⟨e,heU,P,E,_,hPe,hP,hKer,hPE,hE⟩ :=
    other_end_actual_open_axis_cap_contains_same_native_projection_product U hU hN d hd'
  obtain ⟨R,hA⟩ := hArea e heU P hP hKer
  obtain ⟨r,hr,s,hD⟩ := hDisk e heU P E hPE hE R
  have hB : ∀ᶠ n : ℕ in atTop, ball (P ((x ∘ σ) n)) r ⊆ P '' Ω R := by
    filter_upwards [hS.eventually (eventually_gt_atTop s)] with n hn
    exact hD (l (σ n)) hn (hf (σ n))
  exact other_end_actual_fixed_plane_finite_area_blocks_escaping_lifted_disks (P '' Ω R) hA
    P r hr (x ∘ σ) d hPe hS hRad hB

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_pairing_eventually_small_from_native_fixed_projection_and_disks

