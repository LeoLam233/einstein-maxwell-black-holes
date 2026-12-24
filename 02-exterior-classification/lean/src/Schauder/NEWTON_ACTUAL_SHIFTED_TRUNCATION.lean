import TOD4_SCHAUDER_NEWTON_ACTUAL_CENTER_SHIFT_SHELL_R2

/-! True shifted truncated annuli in the Newton Hölder argument.
Every displaced point is assigned either to the inner-radius
shell or the outer shell at the same physical center. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

def graphNewtonCenteredOpenClosedAnnulus (y : SpaceModel) (a R : ℝ) : Set SpaceModel :=
  {x | a<‖x-y‖ ∧ ‖x-y‖≤R}

theorem graphNewtonCenteredOpenClosedAnnulus_measurable
    (y : SpaceModel) (a R : ℝ) :
    MeasurableSet (graphNewtonCenteredOpenClosedAnnulus y a R) :=
  (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet.inter
    (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet

theorem actualNewton_norm_between_centers (x y p : SpaceModel) :
    |‖p-x‖-‖p-y‖|≤‖x-y‖ := by
  have H := abs_norm_sub_norm_le (p-x) (p-y)
  have eq : (p-x)-(p-y)= -(x-y) := by abel
  rwa [eq,norm_neg] at H

theorem actualNewton_shifted_truncation_sdiff_two_shells
    (x y p : SpaceModel) (a R s : ℝ) (hStep : ‖x-y‖≤s)
    (hPx : p∈graphNewtonCenteredOpenClosedAnnulus x a R)
    (hPy : p∉graphNewtonCenteredOpenClosedAnnulus y a R) :
    p-x∈graphNewtonAnnulus (a-s) (a+s) ∨
      p-x∈graphNewtonAnnulus (R-s) (R+s) := by
  have hx : a<‖p-x‖ ∧ ‖p-x‖≤R := hPx
  have h := abs_le.mp ((actualNewton_norm_between_centers x y p).trans hStep)
  have h0 := (norm_nonneg _).trans hStep
  by_cases hL : ‖p-y‖≤a
  · exact Or.inl ⟨by linarith only [hx.1,h0],by linarith only [hL,h.2]⟩
  · have H : R<‖p-y‖ := lt_of_not_ge (fun hR=>hPy ⟨lt_of_not_ge hL,hR⟩)
    exact Or.inr ⟨by linarith only [H,h.1],by linarith only [hx.2,h0]⟩

theorem actualNewton_inner_shift_annulus_price (s : ℝ) (hs : 0<s) :
    Integrable (graphNewtonShellPrice s (3*s)) (volume : Measure SpaceModel) ∧
      (∫ x,graphNewtonShellPrice s (3*s) x)=4*Real.pi*Real.log 3 := by
  have h := actualNewton_shell_rpow_integral s (3*s) hs (by linarith)
  have E : 3*s/s=3 := by field_simp [hs.ne']
  exact ⟨h.1,by simpa only [E] using h.2⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphNewtonCenteredOpenClosedAnnulus_measurable
#print axioms EMClassification.Tod4.actualNewton_norm_between_centers
#print axioms EMClassification.Tod4.actualNewton_shifted_truncation_sdiff_two_shells
#print axioms EMClassification.Tod4.actualNewton_inner_shift_annulus_price
