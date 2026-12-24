import CHRONOLOGY_FIXED_CONE_GEOMETRY_R4
import CHRONOLOGY_PHYSICAL_CHART_BRIDGE_R4

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- A fixed cone of physical timelike segments in a local product box.
Normalizing the time difference uses the same inserted vertical as the
volume determinant, and never changes the spacetime metric. -/
theorem nullFlux_box_cone
    (g : MetricField M) (V : (x : M) → TVec x) (p : M)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z₀ : SpaceTimeModel)
    (J : (ℝ × SpaceModel) →L[ℝ] SpaceTimeModel)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hsmall : ‖J‖ * δ ≤ r)
    (hrect : ∀ z ∈ Metric.ball (0 : SpaceTimeModel) r,
      ∀ w ∈ Metric.ball (J (1,0)) r,
        z₀+L.symm z ∈ (extChartAt STModel p).target ∧
        chronologyActualFrameMetric g p L z₀ z w w < 0 ∧
        chronologyActualFrameMetric g p L z₀ z w
          (chronologyActualFrameDirection V p L z₀ z) < 0)
    {x y : ℝ × SpaceModel} (hx : ‖x‖ < δ) (hy : ‖y‖ < δ)
    (ht : x.1 < y.1) (hxy : ‖y.2-x.2‖ < δ*(y.1-x.1)) :
    TimelikePiece g V (chronologyActualFramePoint p L z₀ (J x))
      (chronologyActualFramePoint p L z₀ (J y)) := by
  let a := y.1-x.1
  have ha : 0 < a := sub_pos.mpr ht
  let v : ℝ × SpaceModel := (1,a⁻¹ • (y.2-x.2))
  have he : a • v = y-x := by
    refine Prod.ext ?_ ?_
    · change a*1 = _
      rw [mul_one]
      rfl
    · exact smul_inv_smul₀ ha.ne' _
  have hv : ‖v-(1,0)‖ < δ := by
    change ‖((1:ℝ)-1,a⁻¹ • (y.2-x.2)-0)‖ < δ
    rw [sub_self,sub_zero,Prod.norm_def,norm_zero,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ha]
    exact max_lt_iff.mpr ⟨hδ,by
      rw [← div_eq_inv_mul]
      exact (div_lt_iff₀ ha).mpr hxy⟩
  have hop {u : ℝ × SpaceModel} (hu : ‖u‖ < δ) : ‖J u‖ < r := by
    by_cases hz : ‖J‖ = 0
    · exact lt_of_le_of_lt ((J.le_opNorm u).trans_eq (by rw [hz,zero_mul])) hr
    · exact (lt_of_le_of_lt (J.le_opNorm u)
        (mul_lt_mul_of_pos_left hu (lt_of_le_of_ne (norm_nonneg _) (fun he => hz he.symm)))).trans_le hsmall
  have hv' : J v ∈ Metric.ball (J (1,0)) r := by
    rw [Metric.mem_ball,dist_eq_norm,← map_sub]
    exact hop hv
  let z : ℝ → SpaceTimeModel := fun t => J x + t • (J y - J x)
  have hz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : z t ∈ Metric.ball (0:SpaceTimeModel) r := by
    have hX : J x ∈ Metric.ball (0:SpaceTimeModel) r := by simpa using hop hx
    have hY : J y ∈ Metric.ball (0:SpaceTimeModel) r := by simpa using hop hy
    have hw := (convex_ball (0:SpaceTimeModel) r) hX hY (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
    change (1-t) • J x + t • J y ∈ Metric.ball (0:SpaceTimeModel) r at hw
    have heq : z t = (1-t) • J x + t • J y := by
      unfold z
      rw [smul_sub,sub_smul,one_smul]
      abel
    rwa [heq]
  have hZ : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  have hval₀ : z 0 = J x := by simp [z]
  have hval₁ : z 1 = J y := by simp [z]
  have hR : TimelikePiece g V (chronologyActualFramePoint p L z₀ (z 0))
      (chronologyActualFramePoint p L z₀ (z 1)) := by
    apply chronologyActualFrame_timelikePiece g V p L z₀ z (fun _ => J y-J x)
      hZ.continuousOn (fun t ht => (hrect _ (hz t ht) _ hv').1)
    · intro t _
      simpa only [z,one_smul] using (((hasDerivAt_id' t).smul_const (J y - J x)).const_add (J x))
    · intro t ht
      have hs : J y-J x = a • J v := by rw [← map_sub,← he,map_smul]
      rw [hs]
      exact chronologyWrittenCone_positiveScale _ _ _ _ ha (hrect _ (hz t (Ioo_subset_Icc_self ht)) _ hv').2
  simpa only [hval₀,hval₁] using hR

end
end EMClassification

#print axioms EMClassification.nullFlux_box_cone
