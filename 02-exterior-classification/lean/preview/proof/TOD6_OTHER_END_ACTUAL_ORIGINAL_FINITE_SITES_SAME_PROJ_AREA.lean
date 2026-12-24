import TOD6_OTHER_END_ACTUAL_ORIGINAL_COMPONENT_FINITE_PROJECTED_AREA_COFINAL_R4
import TOD6_OTHER_END_ACTUAL_SELECTED_FITS_ORIGINAL_FINITE_SITE_R4
import TOD6_OTHER_END_ACTUAL_FIXED_ORTHOGONAL_PROJECTION_R2
import TOD2_NORM_ACTUAL_NEGATIVE_LIMIT_AND_HORIZON_RAY_REGION_R2
open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ENNReal
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- The actual finite original site list supplies the nonselected-side
disjointness. With the original GoodSphere in both time directions,
every fixed axis in every genuinely other original end gets its
own finite projected Cartesian tail area. -/
theorem ClassificationInput.other_end_actual_original_nondistinguished_sites_have_finite_area_for_same_projection
    (H : ClassificationInput (M:=M) (S:=S))
    (x₀ : H.outside) (hx₀ : x₀ ∈ H.cutInExterior) :
    ∃ i : Fin H.endCount, ∀ j : Fin H.endCount, j ≠ i → ∀ e : SpaceModel, e ≠ 0 →
      ∀ P : SpaceModel →L[ℝ] LabelPlane, (∀ v, ‖P v‖ ≤ ‖v‖) → P e = 0 →
        ∃ r > (H.finiteEnds j).R₀, volume (P '' {u : SpaceModel |
          r < ‖u‖ ∧ ∃ p ∈ H.cutComponent x₀, p.val = (H.finiteEnds j).ι u}) < (⊤ : ENNReal) := by
  obtain ⟨i,s,hs,hFit,hDis⟩ := H.other_end_actual_selected_tail_fits_one_original_finite_site
  obtain ⟨R,⟨hR,hGood⟩,hGood'⟩ :=
    (((eventually_gt_atTop s).and
      H.norm_actual_GoodSphere_and_rayRegion_eventually_from_original_end).and
      H.horizonTimeReverse.norm_actual_GoodSphere_and_rayRegion_eventually_from_original_end).exists
  have hHR : H.R < R := hs.trans hR
  obtain ⟨x,hx⟩ := NormedSpace.exists_lt_norm ℝ SpaceModel H.R
  let a : ActualEndUnitSphere := ⟨EuclideanSpace.single (0:Fin 3) (1:ℝ),by
    rw [Metric.mem_sphere,dist_zero_right,PiLp.norm_single,Real.norm_eq_abs,abs_one]⟩
  have hC : IsCompact (range (H.actualSphereChart hHR)) :=
    isCompact_range (H.actualSphereChart_continuous hHR)
  have hT : ∀ q ∈ range (H.actualSphereChart hHR), q.val ∈ endTail H.selectedEnd.ι H.R := by
    rintro _ ⟨v,rfl⟩
    exact ⟨R • v.val,by
      change H.R < ‖R • v.val‖
      rw [H.actualSphereRadius_eq hHR]
      exact hHR,(H.actualSphereChart_val hHR v).symm⟩
  refine ⟨i,?_⟩
  intro j hj e he P hP hPe
  let L := innerSL ℝ e
  have heL : 0 < L e := by
    change 0 < inner ℝ e e
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr he)
  exact H.other_end_actual_original_component_has_finite_cartesian_projection x₀ hx₀ x hx
    (H.finiteEnds j) (H.finiteEnds j).R₀ s (hDis j hj) P hP e hPe L heL hHR hR hGood.1 hGood'.1 a hC hT

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_nondistinguished_sites_have_finite_area_for_same_projection



