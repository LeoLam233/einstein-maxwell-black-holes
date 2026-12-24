import TOD2_CORNER_GNC_ACTUAL_METRIC_TIME_SHEET_ORDER

/-! A smooth function is stationary to order m on the same
Gaussian-null sheet exactly when the genuine ∂v read vanishes
through m−1. Rational shift coefficients must preserve this
property, not be postulated stationary independently. -/
namespace EMClassification.WedgeEdge
open Set Filter EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open EMClassification.Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def gncActualTimeFlatOrder (O:Set SpaceTimeModel) (m:ℕ) (f:SpaceTimeModel→ℝ) : Prop :=
  ContDiffOn ℝ ∞ f O ∧ gncRealSheetVanishBelow O (gncActualTimePartial f) m

theorem gnc_actual_time_flat_const (O:Set SpaceTimeModel) (m:ℕ) (a:ℝ) :
    gncActualTimeFlatOrder O m (fun _=>a) := by
  refine ⟨contDiffOn_const,?_⟩
  have E : gncActualTimePartial (fun _=>a)=(fun _=>0) := by funext x;simp [gncActualTimePartial,chartPartial]
  rw [E]
  exact gnc_actual_real_sheet_zero_has_every_order O m

theorem gnc_actual_time_flat_add
    (f g:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O) (m:ℕ)
    (F:gncActualTimeFlatOrder O m f) (G:gncActualTimeFlatOrder O m g) :
    gncActualTimeFlatOrder O m (fun z=>f z+g z) := by
  have A : EqOn (gncActualTimePartial (fun z=>f z+g z))
      (fun z=>gncActualTimePartial f z+gncActualTimePartial g z) O := by
    intro x hx
    exact actual_written_partial_add f g x 0
       ((F.1.contDiffAt (o.mem_nhds hx)).differentiableAt (by simp))
       ((G.1.contDiffAt (o.mem_nhds hx)).differentiableAt (by simp))
  exact ⟨F.1.add G.1,gnc_actual_real_sheet_filtration_preserved_by_open_germ _ _ O o A m
    (gnc_actual_real_sheet_add_filtration _ _ O o
      (gnc_actual_smooth_partial_on_open _ O o F.1 0)
      (gnc_actual_smooth_partial_on_open _ O o G.1 0) m F.2 G.2)⟩

theorem gnc_actual_time_flat_mul
    (f g:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O) (m:ℕ)
    (F:gncActualTimeFlatOrder O m f) (G:gncActualTimeFlatOrder O m g) :
    gncActualTimeFlatOrder O m (fun z=>f z*g z) := by
  let X := fun z=>f z*gncActualTimePartial g z
  let Y := fun z=>g z*gncActualTimePartial f z
  have A : EqOn (gncActualTimePartial (fun z=>f z*g z)) (fun z=>X z+Y z) O := by
    intro x hx
    have H := actual_written_partial_mul f g x 0
       ((F.1.contDiffAt (o.mem_nhds hx)).differentiableAt (by simp))
       ((G.1.contDiffAt (o.mem_nhds hx)).differentiableAt (by simp))
    unfold X Y gncActualTimePartial
    rw [H]
    ring
  have Df := gnc_actual_smooth_partial_on_open _ O o F.1 0
  have Dg := gnc_actual_smooth_partial_on_open _ O o G.1 0
  exact ⟨F.1.mul G.1,gnc_actual_real_sheet_filtration_preserved_by_open_germ _ _ O o A m
    (gnc_actual_real_sheet_add_filtration X Y O o (F.1.mul Dg) (G.1.mul Df) m
      (gnc_actual_real_sheet_left_smooth_multiplier_filtration _ _ O o m F.1 Dg G.2)
      (gnc_actual_real_sheet_left_smooth_multiplier_filtration _ _ O o m G.1 Df F.2))⟩

theorem gnc_actual_time_flat_sub
    (f g:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O) (m:ℕ)
    (F:gncActualTimeFlatOrder O m f) (G:gncActualTimeFlatOrder O m g) :
    gncActualTimeFlatOrder O m (fun z=>f z-g z) := by
  have E : (fun z=>f z-g z)=(fun z=>f z+(-1)*g z) := by funext z;ring
  rw [E]
  exact gnc_actual_time_flat_add _ _ O o m F
    (gnc_actual_time_flat_mul _ _ O o m (gnc_actual_time_flat_const O m (-1)) G)

theorem gnc_actual_time_flat_inv
    (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O) (m:ℕ)
    (F:gncActualTimeFlatOrder O m f) (N:∀x∈O,f x≠0) :
    gncActualTimeFlatOrder O m (fun z=>(f z)⁻¹) := by
  have FS : ContDiffOn ℝ ∞ (fun z=>(f z)⁻¹) O := by
    intro x hx
    have Q : ContDiffAt ℝ ∞ (fun y=>(1:ℝ)/f y) x :=
      contDiffAt_const.div (F.1.contDiffAt (o.mem_nhds hx)) (N x hx)
    simpa only [one_div] using Q.contDiffWithinAt
  let g := fun z=> -((f z)⁻¹)^2
  have GS : ContDiffOn ℝ ∞ g O := (FS.pow 2).neg
  have E : EqOn (gncActualTimePartial (fun z=>(f z)⁻¹)) (g*gncActualTimePartial f) O := by
    intro x hx
    have D := ((F.1.contDiffAt (o.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have H := (hasDerivAt_inv (N x hx)).hasFDerivAt.comp x D
    unfold gncActualTimePartial chartPartial
    change fderiv ℝ (fun z=>(f z)⁻¹) x (eAxis 0)=_
    change HasFDerivAt (fun z=>(f z)⁻¹) _ x at H
    rw [H.fderiv]
    simp [g,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,inv_pow,mul_comm]
  exact ⟨FS,gnc_actual_real_sheet_filtration_preserved_by_open_germ _ _ O o E m
    (gnc_actual_real_sheet_left_smooth_multiplier_filtration _ _ O o m GS
      (gnc_actual_smooth_partial_on_open _ O o F.1 0) F.2)⟩

theorem gnc_actual_time_flat_weakens
    (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (m n:ℕ) (M:m≤n)
    (F:gncActualTimeFlatOrder O n f) : gncActualTimeFlatOrder O m f :=
  ⟨F.1,gnc_actual_real_sheet_filtration_weakens _ _ m n M F.2⟩

theorem gnc_actual_time_flat_coordinate_derivative
    (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ) (j:Ix4)
    (F:gncActualTimeFlatOrder O n f) (k:ℕ) (h:if j=1 then k+1≤n else k≤n) :
    gncActualTimeFlatOrder O k (fun z=>chartPartial f z j) := by
  refine ⟨gnc_actual_smooth_partial_on_open _ O o F.1 j,?_⟩
  have E : EqOn (gncActualTimePartial (fun z=>chartPartial f z j))
      (fun z=>chartPartial (gncActualTimePartial f) z j) O := by
    intro x hx
    exact actual_scalarChartPartial_second_symm f x
      ((F.1.contDiffAt (o.mem_nhds hx)).of_le (by simp)) 0 j
  apply gnc_actual_real_sheet_filtration_preserved_by_open_germ _ _ O o E k
  by_cases J:j=1
  · subst j
    apply gnc_actual_real_sheet_radial_derivative_costs_one_order
    exact gnc_actual_real_sheet_filtration_weakens _ _ _ _ (by simpa using h) F.2
  · exact gnc_actual_real_sheet_tangential_derivative_preserves_order _ O o
      (gnc_actual_smooth_partial_on_open _ O o F.1 0) k j J
      (gnc_actual_real_sheet_filtration_weakens _ _ _ _ (by simpa only [ite_eq_right J] using h) F.2)

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_time_flat_mul
#print axioms EMClassification.WedgeEdge.gnc_actual_time_flat_inv
#print axioms EMClassification.WedgeEdge.gnc_actual_time_flat_coordinate_derivative