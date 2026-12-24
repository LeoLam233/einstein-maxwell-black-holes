import TOD6_OTHER_END_ACTUAL_SELECTED_FITS_ORIGINAL_FINITE_SITE_R4
import TOD6_OTHER_END_ACTUAL_COMPARISON_FILLS_SAME_SELECTED_SIDE_R3
import TOD6_OTHER_END_ACTUAL_ARBITRARY_TAIL_ESCAPES_CUT_COMPACT
import TOD6_OTHER_END_ACTUAL_SELECTED_MISSES_FINITE_SITE_INNER_BAND_R2
import TOD6_OTHER_END_ACTUAL_SELECTED_MISSES_FIXED_SITE_SPHERE_R3
import TOD6_OTHER_END_ACTUAL_INNER_RADIAL_PATHS_UNIFORM_SPEED_R3
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The selected marking and one original finite-cover marking define
the same cofinal portion of the actual cut. This pays both directions:
no part of the matched site's remote region is left as a spurious
second exterior end. -/
theorem ClassificationInput.other_end_actual_selected_matches_one_finite_site_cofinally
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃ i : Fin H.endCount,
      (∃ R > H.R, endTail H.selectedEnd.ι R ⊆
        endTail (H.finiteEnds i).ι (H.finiteEnds i).R₀) ∧
      ∀ r > H.R, ∃ b > (H.finiteEnds i).R₀,
        endTail (H.finiteEnds i).ι b ⊆ endTail H.selectedEnd.ι r := by
  obtain ⟨i,R,hR,hFit,hDis⟩ := H.other_end_actual_selected_tail_fits_one_original_finite_site
  refine ⟨i,⟨R,hR,hFit⟩,?_⟩
  intro r hr
  obtain ⟨a,ha,hClosed⟩ := H.other_end_actual_selected_closed_tail_is_closed_in_ambient
  let r' := max a r
  have hr' : H.R < r' := hr.trans_le (le_max_right _ _)
  let A := H.selectedEnd
  let E := H.finiteEnds i
  let U : Set SpaceModel := {x | ‖x‖ = r'}
  let K := A.cutChart '' U
  have hU : IsCompact U := by
    have he : U = Metric.sphere 0 r' := by ext x; simp [U]
    rw [he]
    exact isCompact_sphere _ _
  have hK : IsCompact K := hU.image_of_continuousOn (A.chartSmooth.continuousOn.mono
    (fun _ hx => (H.beyond_original_radius.trans hr').trans_le hx.symm.le))
  obtain ⟨b,hb,hAway⟩ := H.other_end_actual_arbitrary_marked_tail_avoids_compact_original_cut E K hK
  have hSep : Disjoint (endTail E.ι b) (A.ι '' U) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩ ⟨x,hx,hEq⟩
    have hX : A.R₀ < ‖x‖ := (H.beyond_original_radius.trans hr').trans_le hx.symm.le
    have hEq' : A.cutChart x = E.cutChart y :=
      H.cut.embedding.injective ((A.sameCut hX).symm.trans (hEq.trans (E.sameCut (hb.trans hy))))
    exact hAway y hy ⟨x,hx,hEq'⟩
  obtain ⟨D,hD,hShort⟩ := H.other_end_actual_marked_inner_radial_paths_uniform_speed E b hb
  obtain ⟨c,hc,hBand⟩ := H.other_end_actual_selected_cannot_stay_in_finite_site_inner_band E b hb D hD
    hShort (H.other_end_actual_selected_far_tail_misses_same_fixed_site_sphere E b hb)
  obtain ⟨x,hx⟩ := NormedSpace.exists_lt_norm ℝ SpaceModel (max (max R r') c)
  have hxR : R < ‖x‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hx
  have hxr : r' < ‖x‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hx
  have hxc : c < ‖x‖ := (le_max_right _ _).trans_lt hx
  obtain ⟨y,hy,hEq⟩ := hFit ⟨x,hxR,rfl⟩
  have hHit : (endTail E.ι b ∩ endTail A.ι r').Nonempty :=
    ⟨A.ι x,⟨y,hBand x hxc y hy hEq,hEq⟩,⟨x,hxr,rfl⟩⟩
  have hFill :=
    H.other_end_actual_comparison_far_tail_fills_same_selected_side E r' b hr' hb
      (hClosed r' (le_max_left _ _)) hSep hHit
  refine ⟨b,hb,hFill.trans ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,(show r < ‖z‖ from (le_max_right a r).trans_lt hz),rfl⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_selected_matches_one_finite_site_cofinally



