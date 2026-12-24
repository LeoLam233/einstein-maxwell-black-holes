import TOD6_OTHER_END_ACTUAL_FAR_FRONTIER_HAS_SAME_COMPONENT_LABEL
import TOD6_OTHER_END_ACTUAL_MARKED_FRONTIER_NOT_IN_DOC
import TOD6_OTHER_END_ACTUAL_FINITE_AREA_DISTANT_FRONTIER_R5
import TOD6_OTHER_END_ACTUAL_ORIGINAL_FINITE_SITES_SAME_PROJ_AREA
import TOD6_OTHER_END_ACTUAL_FIXED_PROJECTION_NATIVE_CARTESIAN_PRODUCT
import DOC_ACTUAL_FAR_ORBIT_TAIL_PATH_CONNECTED
open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ENNReal
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- In the chosen component, possible escape of interior points gives actual
arbitrarily distant boundary labels approached by that same component. The
finite projection is proved on the far tail only; no false finiteness assertion
about the inner part of the coordinate chart is needed. -/
theorem ClassificationInput.other_end_actual_unbounded_component_produces_distant_genuine_labelled_boundary
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.outside) (hx₀ : x₀ ∈ H.cutInExterior)
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (r₀ t₀ : ℝ) (hDis : Disjoint (endTail E.ι r₀) (endTail H.selectedEnd.ι t₀))
    (hCof : ∀ a : ℝ, ∃ u : SpaceModel, a < ‖u‖ ∧ E.R₀ < ‖u‖ ∧
      ∃ p ∈ H.cutComponent x₀, p.val = E.ι u) :
    ∀ a : ℝ, ∃ u : SpaceModel, a < ‖u‖ ∧ E.R₀ < ‖u‖ ∧
      ∃ l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside),
      l.point = E.ι u ∧ l.point ∉ H.outside ∧
      l ∈ closure {k | ∃ p ∈ H.cutComponent x₀, p.val = k.point} := by
  obtain ⟨R,⟨ht,hG⟩,hG'⟩ :=
    (((eventually_gt_atTop t₀).and H.norm_actual_GoodSphere_and_rayRegion_eventually_from_original_end).and
      H.horizonTimeReverse.norm_actual_GoodSphere_and_rayRegion_eventually_from_original_end).exists
  have hR : H.R < R := hG.1.far
  obtain ⟨x,hx⟩ := NormedSpace.exists_lt_norm ℝ SpaceModel H.R
  let e : ActualEndUnitSphere := ⟨EuclideanSpace.single (0:Fin 3) (1:ℝ),by
    rw [Metric.mem_sphere,dist_zero_right,PiLp.norm_single,Real.norm_eq_abs,abs_one]⟩
  have hNon : e.val ≠ 0 := by
    intro hz
    have hNorm := norm_eq_of_mem_sphere e
    rw [hz,norm_zero] at hNorm
    exact zero_ne_one hNorm
  obtain ⟨π,_,hSur,hCon,hKer,_,_⟩ := other_end_actual_fixed_projection_has_native_cartesian_product e.val hNon
  let ℓ := innerSL ℝ e.val
  have hℓ : 0 < ℓ e.val := by change 0 < inner ℝ e.val e.val; exact real_inner_self_pos.mpr hNon
  have hTail : ∀ q ∈ range (H.actualSphereChart hR), q.val ∈ endTail H.selectedEnd.ι H.R := by
    rintro _ ⟨v,rfl⟩
    exact ⟨R • v.val,by change H.R < ‖R • v.val‖; rw [H.actualSphereRadius_eq hR]; exact hR,
      (H.actualSphereChart_val hR v).symm⟩
  obtain ⟨r,hr,hArea⟩ := H.other_end_actual_original_component_has_finite_cartesian_projection
    x₀ hx₀ x hx E r₀ t₀ hDis π hCon e.val ((hKer _).mpr (Submodule.mem_span_singleton_self _)) ℓ hℓ
    hR ht hG.1 hG'.1 e (isCompact_range (H.actualSphereChart_continuous hR)) hTail
  let Ω := {u : SpaceModel | r < ‖u‖ ∧ ∃ p ∈ H.cutComponent x₀, p.val = E.ι u}
  let D := {u : SpaceModel | E.R₀ < ‖u‖ ∧ ∃ p ∈ H.cutComponent x₀, p.val = E.ι u}
  have hΩ : Ω ⊆ D := fun _ hu => ⟨hr.trans hu.1,hu.2⟩
  have hConn (a : ℝ) : IsPreconnected {u : SpaceModel | a < ‖u‖} := by
    by_cases h : 0 ≤ a
    · exact (actualFarSpatialTail_pathConnected a h).isConnected.isPreconnected
    · have hEq : {u : SpaceModel | a < ‖u‖} = univ := eq_univ_of_forall (fun u => (lt_of_not_ge h).trans_le (norm_nonneg u))
      rw [hEq]
      exact isPreconnected_univ
  have hEsc (a : ℝ) : ∃ u ∈ Ω, a < ‖u‖ := by
    obtain ⟨u,hu,_,hU⟩ := hCof (max a r)
    exact ⟨u,⟨(le_max_right _ _).trans_lt hu,hU⟩,(le_max_left _ _).trans_lt hu⟩
  have hDist := other_end_actual_finite_area_has_arbitrarily_distant_frontier Ω π hSur e.val hNon
    ((hKer _).mpr (Submodule.mem_span_singleton_self _)) hArea hConn hEsc
  intro a
  obtain ⟨u,hu,hRad⟩ := hDist (max a r)
  have hur : r < ‖u‖ := (le_max_right a r).trans_lt hRad
  have hDr : u ∈ frontier D := by
    refine ⟨closure_mono hΩ hu.1,?_⟩
    intro hInside
    have hFar : {v : SpaceModel | r < ‖v‖} ∈ 𝓝 u := (isOpen_lt continuous_const continuous_norm).mem_nhds hur
    have hDnb : D ∈ 𝓝 u := mem_interior_iff_mem_nhds.mp hInside
    exact hu.2 (mem_interior_iff_mem_nhds.mpr (mem_of_superset (inter_mem hFar hDnb) (fun _ ht => ⟨ht.1,ht.2.2⟩)))
  obtain ⟨l,he,hCl⟩ := H.other_end_actual_far_frontier_has_a_same_component_label E x₀ u (hr.trans hur) hDr
  have ho := H.other_end_actual_marked_frontier_is_not_inside_exterior x₀ hx₀ E u (hr.trans hur) hDr
  have hSets : {k : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside) | ∃ p ∈ H.cutComponent x₀, k.point = p.val} =
      {k | ∃ p ∈ H.cutComponent x₀, p.val = k.point} := by
    ext k
    constructor <;> rintro ⟨p,hp,h⟩ <;> exact ⟨p,hp,h.symm⟩
  rw [hSets] at hCl
  exact ⟨u,(le_max_left a r).trans_lt hRad,hr.trans hur,l,he,(by rw [he]; exact ho),hCl⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_unbounded_component_produces_distant_genuine_labelled_boundary
