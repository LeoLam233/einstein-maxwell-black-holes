import TOD6_OTHER_END_ACTUAL_TWO_SIGNED_ROOTS_ONE_ROOM_R2
import TOD6_OTHER_END_ACTUAL_ACTIVE_CONSTRAINT_SAME_PROJECTION_ROOT
open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Convert the two original signed physical cut functions to the
single fixed Cartesian projection product, keeping the exact axis
derivatives. The same side is the literal preimage of the original cut. -/
theorem other_end_actual_two_signed_constraints_same_projection_and_exact_center_slopes
    (D : Set SpaceModel) (f g : SpaceModel → ℝ)
    (x e : SpaceModel) (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel) (hE : E (0,1) = e)
    (hf : f x = 0) (hg : g x = 0)
    (hF : ContDiffAt ℝ ∞ f x) (hG : ContDiffAt ℝ ∞ g x)
    (hFD : ∀ᶠ q in 𝓝 x, DifferentiableAt ℝ f q)
    (hGD : ∀ᶠ q in 𝓝 x, DifferentiableAt ℝ g q)
    (hfP : 0 < fderiv ℝ f x e) (hgP : 0 < fderiv ℝ g x e)
    (hSign : ∀ᶠ q in 𝓝 x, q ∈ D ↔ 0 < f q ∧ 0 < g q) :
    let Q := fun z : LabelPlane × ℝ => x+E z
    ∃ s t : LabelPlane → ℝ, s 0 = 0 ∧ t 0 = 0 ∧
      ContDiffAt ℝ ∞ s 0 ∧ ContDiffAt ℝ ∞ t 0 ∧
      (∀ w : LabelPlane, fderiv ℝ s 0 w = -fderiv ℝ f x (E (w,0)) / fderiv ℝ f x e) ∧
      (∀ w : LabelPlane, fderiv ℝ t 0 w = -fderiv ℝ g x (E (w,0)) / fderiv ℝ g x e) ∧
      ∃ r > 0, ∃ ρ > 0, ∀ y ∈ ball 0 r,
        (s y ∈ Ioo (-ρ) ρ ∧ f (Q (y,s y)) = 0) ∧
        (t y ∈ Ioo (-ρ) ρ ∧ g (Q (y,t y)) = 0) ∧
        StrictMonoOn (fun z => f (Q (y,z))) (Ioo (-ρ) ρ) ∧
        StrictMonoOn (fun z => g (Q (y,z))) (Ioo (-ρ) ρ) ∧
        (∀ z ∈ Ioo (-ρ) ρ, Q (y,z) ∈ D ↔ 0 < f (Q (y,z)) ∧ 0 < g (Q (y,z))) := by
  intro Q
  let p : LabelPlane × ℝ := 0
  have h0 : Q p = x := by simp [Q,p]
  have hQ : ContDiff ℝ ∞ Q := contDiff_const.add E.contDiff
  have hQ' (q : LabelPlane × ℝ) : HasFDerivAt Q E.toContinuousLinearMap q :=
    (E.toContinuousLinearMap.hasFDerivAt).const_add x
  have hT : Tendsto Q (𝓝 p) (𝓝 x) := h0 ▸ hQ.continuous.continuousAt.tendsto
  have hFit (u : SpaceModel → ℝ) (hu : u x = 0) (hU : ContDiffAt ℝ ∞ u x)
      (hUD : ∀ᶠ q in 𝓝 x, DifferentiableAt ℝ u q) (hp : 0 < fderiv ℝ u x e) :
      (u ∘ Q) p = 0 ∧ ContDiffAt ℝ ∞ (u ∘ Q) p ∧
      (∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (u ∘ Q) q) ∧
      0 < fderiv ℝ (u ∘ Q) p (0,1) := by
    have hv : ContDiffAt ℝ ∞ u (Q p) := h0.symm ▸ hU
    refine ⟨by simpa only [Function.comp_apply,h0] using hu,hv.comp p hQ.contDiffAt,?_,?_⟩
    · filter_upwards [hT.eventually hUD] with q hq
      exact hq.comp q (hQ' q).differentiableAt
    · rw [(hv.differentiableAt (by simp) |>.hasFDerivAt.comp p (hQ' p)).fderiv,
        ContinuousLinearMap.comp_apply]
      simpa only [ContinuousLinearEquiv.coe_coe,hE,h0] using hp
  obtain ⟨hF₀,hF',hDF,hPF⟩ := hFit f hf hF hFD hfP
  obtain ⟨hG₀,hG',hDG,hPG⟩ := hFit g hg hG hGD hgP
  obtain ⟨s,t,hs,ht,hS,hT',hDs,hDt,hR⟩ := other_end_actual_two_signed_roots_share_one_original_room
    (Q ⁻¹' D) (f ∘ Q) (g ∘ Q) hF₀ hG₀ hF' hG' hDF hDG hPF hPG (hT.eventually hSign)
  have hRead (u : SpaceModel → ℝ) (hu : ContDiffAt ℝ ∞ u x)
      (z : LabelPlane × ℝ) : fderiv ℝ (u ∘ Q) p z = fderiv ℝ u x (E z) := by
    have h : HasFDerivAt u (fderiv ℝ u x) (Q p) := h0.symm ▸ (hu.differentiableAt (by simp)).hasFDerivAt
    rw [(h.comp p (hQ' p)).fderiv]
    rfl
  refine ⟨s,t,hs,ht,hS,hT',?_,?_,hR⟩
  · intro w
    have he := hDs w
    change _ = -fderiv ℝ (f ∘ Q) p (w,0) / fderiv ℝ (f ∘ Q) p (0,1) at he
    rwa [hRead f hF,hRead f hF,hE] at he
  · intro w
    have he := hDt w
    change _ = -fderiv ℝ (g ∘ Q) p (w,0) / fderiv ℝ (g ∘ Q) p (0,1) at he
    rwa [hRead g hG,hRead g hG,hE] at he

end
end EMClassification
#print axioms EMClassification.other_end_actual_two_signed_constraints_same_projection_and_exact_center_slopes
