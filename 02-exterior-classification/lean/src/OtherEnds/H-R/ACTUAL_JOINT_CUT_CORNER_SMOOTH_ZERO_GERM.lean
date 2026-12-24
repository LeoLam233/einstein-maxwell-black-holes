import TOD2_WEDGE_ORIGINAL_ACTUAL_TWO_AXIS_GRAPHS_R2
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- An invertible pair of actual transverse derivatives puts the two
simultaneous cut constraints on one smooth one-parameter branch (Y
is ℝ in the corner). This is a genuine nearby zero-set equivalence,
not a separate solution for each of the two equations. -/
theorem other_end_actual_joint_cut_corner_has_same_smooth_zero_germ
    (f g : Y × (ℝ × ℝ) → ℝ) (p : Y) (z : ℝ × ℝ)
    (hf : f (p,z) = 0) (hg : g (p,z) = 0)
    (hfc : ContDiffAt ℝ ∞ f (p,z)) (hgc : ContDiffAt ℝ ∞ g (p,z))
    (hInv : ((fderiv ℝ (fun w => (f w,g w)) (p,z)).comp
      (ContinuousLinearMap.inr ℝ Y (ℝ × ℝ))).IsInvertible) :
    ∃ b : Y → ℝ × ℝ, b p = z ∧ ContDiffAt ℝ ∞ b p ∧
      (∀ᶠ x in 𝓝 (p,z), (f x = 0 ∧ g x = 0) ↔ b x.1 = x.2) := by
  let F := fun w : Y × (ℝ × ℝ) => (f w,g w)
  have hF : ContDiffAt ℝ ∞ F (p,z) := hfc.prodMk hgc
  let b := hF.implicitFunction (by decide) hInv
  have hb : ContDiffAt ℝ ∞ b p := hF.contDiffAt_implicitFunction _ _
  have he : ∀ᶠ w in 𝓝 (p,z), F w = F (p,z) ↔ b w.1 = w.2 :=
    hF.eventually_apply_eq_iff_implicitFunction _ _
  refine ⟨b,he.self_of_nhds.mp rfl,hb,?_⟩
  filter_upwards [he] with w hw
  simpa only [F,Prod.mk.injEq,hf,hg] using hw

end
end EMClassification
#print axioms EMClassification.other_end_actual_joint_cut_corner_has_same_smooth_zero_germ
