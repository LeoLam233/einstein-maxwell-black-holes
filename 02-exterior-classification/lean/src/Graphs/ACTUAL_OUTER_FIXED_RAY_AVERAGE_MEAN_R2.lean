import TOD4_GRAPH_ACTUAL_OUTER_HEIGHT_KERNEL_R5

/-! The average is taken over the same physical Cartesian ball,
with its genuine Haar volume. This moves the pointwise segment
inequality to the exact double integral before exchanging
its parameter and spatial point. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology BigOperators
noncomputable section

def actualOuterGraphBallMean (U : Set SpaceModel) (w : SpaceModel→ℝ) : ℝ :=
  (∫ y in U,w y)/(volume : Measure SpaceModel).real U

theorem actualOuterHeight_same_ray_bound_controls_true_ball_mean
    (U : Set SpaceModel) (w K : SpaceModel→ℝ) (x : SpaceModel)
    (V₀ : 0<(volume : Measure SpaceModel).real U)
    (Vf : (volume : Measure SpaceModel) U<⊤)
    (wI : IntegrableOn w U volume) (KI : IntegrableOn K U volume)
    (ray : ∀ᵐ y ∂((volume : Measure SpaceModel).restrict U),|w x-w y|≤K y) :
    |w x-actualOuterGraphBallMean U w|≤(∫ y in U,K y)/(volume : Measure SpaceModel).real U := by
  let μ := (volume : Measure SpaceModel).restrict U
  let V := (volume : Measure SpaceModel).real U
  have μV : μ.real univ=V := by
    unfold μ V Measure.real
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  let _ : IsFiniteMeasure μ := ⟨by
    unfold μ
    rwa [Measure.restrict_apply MeasurableSet.univ,univ_inter]⟩
  have I : Integrable (fun y=>w x-w y) μ := (integrable_const (w x)).sub wI
  have D : V*(w x-actualOuterGraphBallMean U w)=∫ y,(w x-w y) ∂μ := by
    rw [integral_sub (integrable_const _) wI,integral_const,smul_eq_mul,μV]
    unfold actualOuterGraphBallMean
    change V*(w x-(∫ y,w y ∂μ)/V)=V*w x-(∫ y,w y ∂μ)
    field_simp [show V≠0 from V₀.ne']
  have Q : |∫ y,(w x-w y) ∂μ|≤∫ y,K y ∂μ := by
    have n := norm_integral_le_integral_norm (μ:=μ) (fun y=>w x-w y)
    have n' : |∫ y,(w x-w y) ∂μ|≤∫ y,|w x-w y| ∂μ := by simpa only [Real.norm_eq_abs] using n
    exact n'.trans (integral_mono_ae I.abs KI ray)
  rw [←D,abs_mul,abs_of_pos (show 0<V from V₀)] at Q
  exact (le_div_iff₀ V₀).2 (by simpa only [mul_comm] using Q)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOuterHeight_same_ray_bound_controls_true_ball_mean
