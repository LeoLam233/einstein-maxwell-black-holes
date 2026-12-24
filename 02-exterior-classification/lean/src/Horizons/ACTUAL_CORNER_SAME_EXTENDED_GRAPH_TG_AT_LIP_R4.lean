import TOD6_HORIZON_ACTUAL_CORNER_PHYSICAL_SECOND_TANGENT_CONTINUOUS_R3
import TOD6_HORIZON_ACTUAL_CORNER_PHYSICAL_CONORMAL_ZERO_EXACT_TANGENT

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem original_corner_open_eqOn_preserves_first_second_written_slots
    (f g : E → V) (W : Set E) (hW : IsOpen W) (h : EqOn f g W) (x : E) (hx : x ∈ W) :
    fderiv ℝ f x = fderiv ℝ g x ∧
      fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ g) x := by
  have h₁ (y : E) (hy : y ∈ W) : fderiv ℝ f y = fderiv ℝ g y := by
    have he : f =ᶠ[𝓝 y] g :=
      Filter.Eventually.mono (show ∀ᶠ z in 𝓝 y, z ∈ W from hW.mem_nhds hy) (fun _ hz => h hz)
    exact he.fderiv_eq
  have h₂ : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g :=
    Filter.Eventually.mono (show ∀ᶠ z in 𝓝 x, z ∈ W from hW.mem_nhds hx) h₁
  exact ⟨h₁ x hx,h₂.fderiv_eq⟩

theorem original_corner_same_extended_actual_graph_second_tangent_at_lip
    (G : Cov2) (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) (z : SpaceTimeModel)
    (b c : SpaceModel → ℝ) (W : Set SpaceModel) (hW : IsOpen W)
    (h : EqOn c b W) (x : SpaceModel) (hx : x ∈ closure W) (hc : ContDiffAt ℝ ∞ c x)
    (hΓ : ContinuousAt (chartGamma G) (z+L (c x,x)))
    (hb : ∀ y ∈ W, DifferentiableAt ℝ b y)
    (hTG : ∀ y ∈ W, let X := fun w => z+L (b w,w)
      ∀ u v : SpaceModel, ∃ w, fderiv ℝ X y w = immersionSecond G X y u v) :
    let X := fun y => z+L (c y,y)
    ∀ u v : SpaceModel, originalCornerAmbientConormal L (fderiv ℝ c x) (immersionSecond G X x u v) = 0 := by
  dsimp only
  intro u v
  let X := fun y => z+L (c y,y)
  let Y := fun y => z+L (b y,y)
  let P := fun y => originalCornerAmbientConormal L (fderiv ℝ c y) (immersionSecond G X y u v)
  have hC : ContinuousAt P x :=
    original_corner_continuous_physical_second_tangent_residual G L z c x u v hc hΓ
  have hEq : EqOn X Y W := fun y hy => by simp only [X,Y,h hy]
  have hZero : ∀ y ∈ W, P y = 0 := by
    intro y hy
    have hD := original_corner_open_eqOn_preserves_first_second_written_slots c b W hW h y hy
    have hD' := original_corner_open_eqOn_preserves_first_second_written_slots X Y W hW hEq y hy
    obtain ⟨w,hw⟩ := hTG y hy u v
    change fderiv ℝ Y y w = immersionSecond G Y y u v at hw
    have hF : fderiv ℝ Y y w = L ((fderiv ℝ b y) w,w) := by
      have hh := ((L.hasFDerivAt.comp y ((hb y hy).hasFDerivAt.prodMk (hasFDerivAt_id y))).const_add z).fderiv
      exact congrArg (fun f : SpaceModel →L[ℝ] SpaceTimeModel => f w) hh
    change originalCornerAmbientConormal L (fderiv ℝ c y) (immersionSecond G X y u v) = 0
    rw [hD.1,immersionSecond_apply,hD'.1,hD'.2,hEq hy,←immersionSecond_apply,←hw,hF]
    change (L.symm (L ((fderiv ℝ b y) w,w))).1 -
      fderiv ℝ b y (L.symm (L ((fderiv ℝ b y) w,w))).2 = 0
    simp only [L.symm_apply_apply,sub_self]
  exact horizon_corner_exact_hessian_pass_to_selected_lip W x hx P (fun _ => ()) (fun _ => 0)
    hC continuousAt_const continuousAt_const hZero

end
end EMClassification
#print axioms EMClassification.original_corner_open_eqOn_preserves_first_second_written_slots
#print axioms EMClassification.original_corner_same_extended_actual_graph_second_tangent_at_lip
