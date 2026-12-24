import TOD2_CORNER_GNC_ACTUAL_QUADRANT_FIELD_CHANGE_R2

/-! C30R actual artificial completed corner: one original period
v↦v+P in the open GNC wedge is exactly (A,B)↦(a A,B/a),
a=e^(κP). Both genuine pulled tensors have exact matching weights
before any boundary continuation. -/
namespace EMClassification.WedgeEdge
noncomputable section
set_option autoImplicit false

def gncQuadrantBoostVelocity {U:Type*} (a:ℝ) (v:GNCVector U) : GNCVector U :=
  ((a*v.1.1,v.1.2/a),v.2)

theorem gnc_original_period_moves_log_but_not_radial
    (κ P A B:ℝ) (k:κ≠0) (A₀:0<A) :
    let a := Real.exp (κ*P)
    Real.log (a*A)/κ=Real.log A/κ+P ∧
      κ*(a*A)*(B/a)/2=κ*A*B/2 := by
  let a := Real.exp (κ*P)
  have a₀ : 0<a := Real.exp_pos _
  change Real.log (a*A)/κ=Real.log A/κ+P ∧ κ*(a*A)*(B/a)/2=κ*A*B/2
  constructor
  · rw [Real.log_mul a₀.ne' A₀.ne']
    change (Real.log (Real.exp (κ*P))+Real.log A)/κ=Real.log A/κ+P
    rw [Real.log_exp]
    field_simp [k]
    ring
  · field_simp [a₀.ne']

theorem gnc_artificial_original_boost_preserves_pulled_metric
    {U:Type*} (a B f₁:ℝ) (a₀:a≠0) (h:U→ℝ) (γ:U→U→ℝ) (u w:GNCVector U) :
    gncQuadrantMetricValue (B/a) f₁ h γ
      (gncQuadrantBoostVelocity a u) (gncQuadrantBoostVelocity a w)=
    gncQuadrantMetricValue B f₁ h γ u w := by
  dsimp only [gncQuadrantMetricValue,gncQuadrantBoostVelocity]
  field_simp [a₀]

theorem gnc_artificial_original_boost_preserves_pulled_Faraday
    {U:Type*} (a κ A B:ℝ) (a₀:a≠0) (e:ℂ) (J X₁:U→ℂ) (C:U→U→ℂ)
    (u w:GNCVector U) :
    gncQuadrantFaradayValue κ (a*A) (B/a) e J X₁ C
      (gncQuadrantBoostVelocity a u) (gncQuadrantBoostVelocity a w)=
    gncQuadrantFaradayValue κ A B e J X₁ C u w := by
  dsimp only [gncQuadrantFaradayValue,gncQuadrantBoostVelocity]
  push_cast
  have h : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr a₀
  field_simp [h]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_original_period_moves_log_but_not_radial
#print axioms EMClassification.WedgeEdge.gnc_artificial_original_boost_preserves_pulled_metric
#print axioms EMClassification.WedgeEdge.gnc_artificial_original_boost_preserves_pulled_Faraday
