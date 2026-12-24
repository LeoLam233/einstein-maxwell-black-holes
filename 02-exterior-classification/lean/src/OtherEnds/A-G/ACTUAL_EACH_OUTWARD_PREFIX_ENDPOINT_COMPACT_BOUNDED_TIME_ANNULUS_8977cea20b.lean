import TOD6_OTHER_END_ACTUAL_TRUE_BOUNDED_TIME_PREFIX_RADIAL_BOUNDS_READ_BACK_ITS_INITIAL_POINT
import TOD6_OTHER_END_ACTUAL_EVERY_COMPACT_ANNULAR_RETAINED_LABEL_HAS_AN_ORIGINAL_ANGLE_ROOM_R2
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- At bounded times all genuine prefix endpoints live in the compact
annulus of that very component and both original closed horizons. The
point bound here is not an unlabelled compactness substitute. -/
theorem OriginalKIDEndContext.other_end_actual_every_bounded_time_prefix_has_endpoint_in_its_physical_label_annulus
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ r ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ s A : ℝ, r≤A →
    ∀ (x : SpaceModel) (l₀ : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)) (B t : ℝ),
      0<t → t≤B → ∀ l, OtherEndMarkedCornerPrefix Q x₀ s A x l₀ t l →
        l∈Q.raw.otherEndActualBoundaryCarrier Q.selectedEnd x₀ ‖x‖ (‖x‖+2*B) ∩
          {k | k.point∈Q.raw.HplusClosed ∧ k.point∈Q.raw.HminusClosed} := by
  obtain ⟨r,hr,hRad⟩ := Q.other_end_actual_true_prefix_has_all_time_radial_bounds
  refine ⟨r,hr,?_⟩
  intro x₀ s A hA x l₀ B t ht hB l hP
  obtain ⟨c,L,hx,_,hl,h0,hLoc⟩ := hP
  obtain ⟨hMin,hMax⟩ := hRad x₀ s A hA c L t ht.le h0 hLoc t ⟨ht.le,le_rfl⟩
  rw [hx] at hMin hMax
  have hLo : ‖x‖≤‖c t‖ := by
    by_contra! hh
    nlinarith [sq_nonneg t,mul_pos (sub_pos.mpr hh) (show 0<‖x‖+‖c t‖ by linarith [norm_nonneg (c t)])]
  obtain ⟨D,hD,hL,_⟩ := (hLoc t ⟨ht.le,le_rfl⟩).2.2.self_of_nhds.2.2
  have hLab : D.c.l=l := hL.trans hl
  rw [←hLab]
  have hClSet : {k : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside) | ∃ p∈Q.raw.cutComponent x₀,p.val=k.point} =
      {k | ∃ p∈Q.raw.cutComponent x₀,k.point=p.val} := by
    ext k; constructor <;> rintro ⟨p,hp,he⟩ <;> exact ⟨p,hp,he.symm⟩
  refine ⟨⟨⟨⟨D.c.x,?_,D.c.marked.symm⟩,hClSet ▸ D.c.in_component_closure⟩,D.c.outside_boundary⟩,
    D.c.future,D.c.past⟩
  rw [hD]
  exact ⟨hLo,by linarith⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_every_bounded_time_prefix_has_endpoint_in_its_physical_label_annulus
