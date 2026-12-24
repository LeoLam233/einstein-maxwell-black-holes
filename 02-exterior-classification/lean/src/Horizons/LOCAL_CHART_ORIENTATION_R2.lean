import TOD4_ACTUAL_ORIENTATION_R6

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
open Tod4
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

def horizonOrientationLocalSign (p₀ p : M) (x : SpaceTimeModel) : ℝ :=
  let D := orientationTransitionDet p₀ p ((extChartAt STModel p).symm x)
  D / |D|

theorem horizon_orientationRatio_unit (r : ℝ) (hr : r ≠ 0) :
    r/|r| = 1 ∨ r/|r| = -1 := by
  rcases lt_or_gt_of_ne hr with h | h
  · right
    rw [abs_of_neg h]
    exact (div_eq_iff (neg_ne_zero.mpr hr)).mpr (by ring)
  · left
    rw [abs_of_pos h,div_self hr]

theorem horizon_orientationRatio_transition (a b c : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : b = c*a) :
    0 < (a/|a|)*(b/|b|)*c := by
  have ha' : 0 < |a| := abs_pos.mpr ha
  have hb' : 0 < |b| := abs_pos.mpr hb
  have hf : (a/|a|)*(b/|b|)*c = (a*c)^2/(|a| * |b|) := by
    field_simp
    rw [h]
    ring
  rw [hf]
  exact div_pos (sq_pos_of_ne_zero (mul_ne_zero ha hc)) (mul_pos ha' hb')

def horizon_local_chart_orientation (p₀ : M) :
    ActualOrientationOn ((extChartAt STModel p₀).source) where
  sign := horizonOrientationLocalSign p₀
  continuous p := by
    let e := extChartAt STModel p
    let f := extChartAt STModel p₀
    let U := e.target ∩ e.symm ⁻¹' f.source
    have hMap : MapsTo e.symm U (f.source ∩ e.source) :=
      fun x hx => ⟨hx.2,e.map_target hx.1⟩
    have hd := (actualOrientationTransition_continuousOn p₀ p).comp
      ((continuousOn_extChartAt_symm p).mono inter_subset_left) hMap
    exact hd.div hd.abs (fun x hx => abs_ne_zero.mpr
      (actualOrientationTransition_nonzero (hMap hx).1 (hMap hx).2))
  sign_unit p x hx hbase :=
    horizon_orientationRatio_unit _ (actualOrientationTransition_nonzero hbase ((extChartAt STModel p).map_target hx))
  transitions p q y hbase hp hq := by
    unfold horizonOrientationLocalSign
    rw [(extChartAt STModel p).left_inv hp,(extChartAt STModel q).left_inv hq]
    exact horizon_orientationRatio_transition _ _ _
      (actualOrientationTransition_nonzero hbase hp)
      (actualOrientationTransition_nonzero hbase hq)
      (actualOrientationTransition_nonzero hp hq)
      (actualOrientationTransition_comp hbase hp hq)

end
end EMClassification
#print axioms EMClassification.horizon_local_chart_orientation
