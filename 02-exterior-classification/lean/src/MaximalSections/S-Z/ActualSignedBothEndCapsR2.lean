import C30RTod5StationaryPhysicalPlateauR2
import C30RSeat03RoundedRadius

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section

/-- r is the original positive physical radius. The cutoff modifies
only the radius in the coefficients, never the physical radial
differential. -/
def c30rTod5PhysicalRoundedEndRadius (ε r : ℝ) : ℝ :=
  ε*c30rRealRoundedRadius (r/ε)

def c30rTod5PhysicalSignedEndRadius (ε x : ℝ) : ℝ :=
  c30rTod5PhysicalRoundedEndRadius ε (ε/4+|x|)

theorem c30rTod5_the_actual_signed_radial_band_has_a_single_smooth_positive_plateau_with_its_old_native_units
    (ε : ℝ) (εp : 0<ε) :
    let b := c30rTod5PhysicalRoundedEndRadius ε
    let S := c30rTod5PhysicalSignedEndRadius ε
    ContDiff ℝ ∞ b ∧ (∀ r,0<b r) ∧
      (∀ r,7*ε/16≤r→b r=r) ∧
      (∀ x,|x|<ε/16→S x=ε/3) ∧ ContDiff ℝ ∞ S ∧ (∀ x,0<S x) ∧
      ∀ x,S (-x)=S x := by
  intro b S
  obtain ⟨_,_,_,_,h,p,c,e⟩ :=
    c30r_the_two_fixed_smooth_physical_scales_give_one_literal_transition_with_a_positive_rounded_radius
  have bs : ContDiff ℝ ∞ b := contDiff_const.mul (h.comp (contDiff_id.div_const ε))
  have bp (r : ℝ) : 0<b r := mul_pos εp (p (r/ε))
  have s0 (x : ℝ) (X : |x|<ε/16) : S x=ε/3 := by
    have cut : (ε/4+|x|)/ε≤5/16 := (div_le_iff₀ εp).2 (by linarith only [X])
    change ε*c30rRealRoundedRadius ((ε/4+|x|)/ε)=ε/3
    rw [c _ cut]
    ring
  have ss : ContDiff ℝ ∞ S := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    rcases lt_trichotomy x 0 with xneg|xeq|xpos
    · apply (bs.contDiffAt.comp x
        ((contDiffAt_const (c:=(ε/4))).sub contDiffAt_id)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds xneg] with y Y
      change b (ε/4+|y|)=b (ε/4-y)
      rw [abs_of_neg Y,sub_eq_add_neg]
    · subst x
      apply (contDiffAt_const (c:=ε/3)).congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0<ε/16 by positivity)] with y Y
      apply s0
      simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using Y
    · apply (bs.contDiffAt.comp x
        ((contDiffAt_const (c:=(ε/4))).add contDiffAt_id)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds xpos] with y Y
      change b (ε/4+|y|)=b (ε/4+y)
      rw [abs_of_pos Y]
  refine ⟨bs,bp,?_,s0,ss,fun x=>bp _,fun x=>?_⟩
  · intro r R
    have r' : 7/16≤r/ε := (le_div_iff₀ εp).2 (by linarith only [R])
    change ε*c30rRealRoundedRadius (r/ε)=r
    rw [e _ r']
    field_simp
  · change b (ε/4+|-x|)=b (ε/4+|x|)
    rw [abs_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Both physical model tensors after passing to stationary angular
labels. The Boolean labels are the two different physical models,
not the two copies of the later double. -/
def c30rTod5ActualInnerCappedTensor
    (cyl : Bool) (C κ b : ℝ) (γ : E→L[ℝ]E→L[ℝ]ℝ) (Y W : E)
    (u v : ℝ×ℝ×E) : ℝ :=
  if cyl then c30rTod5StationaryPhysicalCappedTube (C*b^2) (C/b^2) γ (Y+b • W) u v
  else c30rTod5StationaryPhysicalCappedTube (C*(κ*b)^2) C γ Y u v

/-- The original physical radial read is unchanged wherever the
plateau switch is off. Across the actual signed seam the original
normal line is reversed and no angular, time or original EM
stationary label is changed. The corotating drift is preserved in
the whole tensor, including Y+bW on a degenerate model. -/
theorem c30rTod5_both_physical_inner_models_attach_to_their_own_unchanged_radial_and_signed_seam_tensors
    (cyl : Bool) (ε C κ : ℝ) (εp : 0<ε) (Cp : 0<C) (κp : 0<κ)
    (γ : E→L[ℝ]E→L[ℝ]ℝ) (Y W : E)
    (γp : ∀ e : E,e≠0→0<γ e e) :
    let b := c30rTod5PhysicalRoundedEndRadius ε
    let r := c30rTod5PhysicalSignedEndRadius ε
    (∀ x u v,7*ε/16≤x→
      c30rTod5ActualInnerCappedTensor cyl C κ (b x) γ Y W u v =
      c30rTod5ActualInnerCappedTensor cyl C κ x γ Y W u v) ∧
    (∀ x (u v : ℝ×ℝ×E),|x|<ε/16→
      c30rTod5ActualInnerCappedTensor cyl C κ (r x) γ Y W u v =
      c30rTod5ActualInnerCappedTensor cyl C κ (ε/3) γ Y W u v) ∧
    (∀ x (u v : ℝ×ℝ×E),
      c30rTod5ActualInnerCappedTensor cyl C κ (r (-x)) γ Y W
        (u.1,-u.2.1,u.2.2) (v.1,-v.2.1,v.2.2) =
      c30rTod5ActualInnerCappedTensor cyl C κ (r x) γ Y W u v) ∧
    ∀ x,∃ θ : ℝ×ℝ×E,
      let g := c30rTod5ActualInnerCappedTensor cyl C κ (r x) γ Y W
      (∀ u,g θ u=u.1) ∧ g θ θ<0 ∧ ∀ u,u.1=0→u≠0→0<g u u := by
  intro b r
  obtain ⟨_,_,i,p,_,rp,re⟩ :=
    c30rTod5_the_actual_signed_radial_band_has_a_single_smooth_positive_plateau_with_its_old_native_units ε εp
  refine ⟨?_,?_,?_,?_⟩
  · intro x u v X
    exact congrArg (fun y=>c30rTod5ActualInnerCappedTensor cyl C κ y γ Y W u v) (i x X)
  · intro x u v X
    exact congrArg (fun y=>c30rTod5ActualInnerCappedTensor cyl C κ y γ Y W u v) (p x X)
  · intro x u v
    rw [show r (-x)=r x from re x]
    cases cyl <;> simp only [c30rTod5ActualInnerCappedTensor,Bool.false_eq_true,↓reduceIte,
      c30rTod5StationaryPhysicalCappedTube] <;> ring
  · intro x
    let b₀ := r x
    have β : 0<b₀ := rp x
    have sign₁ : 0<C*b₀^2 := by positivity
    have sign₂ : 0<C/b₀^2 := by positivity
    have sign₃ : 0<C*(κ*b₀)^2 := by positivity
    let J : E≃L[ℝ]E := ContinuousLinearEquiv.refl ℝ E
    cases cyl
    · have M := c30rTod5_the_true_stationary_angle_change_reads_the_capped_tensor_and_its_own_temporal_normal
        J (C*(κ*b₀)^2) C 0 sign₃ Cp γ γ (fun _ _=>rfl) Y 0 0 rfl γp
      simp only [zero_smul,add_zero] at M
      exact ⟨(_,0,_),M.2.2.2.1,(M.2.2.2.2.1).trans_lt (neg_lt_zero.mpr (inv_pos.mpr sign₃)),M.2.2.2.2.2.1⟩
    · have M := c30rTod5_the_true_stationary_angle_change_reads_the_capped_tensor_and_its_own_temporal_normal
        J (C*b₀^2) (C/b₀^2) b₀ sign₁ sign₂ γ γ (fun _ _=>rfl) Y W W rfl γp
      exact ⟨(_,0,_),M.2.2.2.1,(M.2.2.2.2.1).trans_lt (neg_lt_zero.mpr (inv_pos.mpr sign₁)),M.2.2.2.2.2.1⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_both_physical_inner_models_attach_to_their_own_unchanged_radial_and_signed_seam_tensors
