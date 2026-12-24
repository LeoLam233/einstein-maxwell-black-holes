import TOD6_OTHER_END_ACTUAL_ORIGINAL_FINITE_SITES_SAME_PROJ_AREA
import DOC_ACTUAL_COVER_TAIL_SHEET
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

/-- The selected sphere, its stationary closed tube, and all the cut
and tail receipts are obtained together at one genuinely far radius. -/
theorem other_end_actual_selected_comparison_sphere_full_receipt
    (H : ClassificationInput (M:=M) (S:=S)) (s : ℝ) :
    ∃ r : ℝ, s < r ∧ ∃ hR : H.R < r,
      let B := range (H.actualSphereChart hR)
      IsCompact B ∧ B.Nonempty ∧ B ⊆ H.cutInExterior ∧
      (∀ q ∈ B, q.val ∈ endTail H.selectedEnd.ι H.R) ∧
      H.GoodSphere r ∧ IsClosed (H.closedTube r) := by
  obtain ⟨R₀,hR₀,hTube⟩ := H.closedTube_eventually
  obtain ⟨r,⟨hs,h₀⟩,hGood⟩ :=
    (((eventually_gt_atTop s).and (eventually_ge_atTop R₀)).and
      H.norm_actual_GoodSphere_and_rayRegion_eventually_from_original_end).exists
  have hR := hR₀.trans_le h₀
  let a : ActualEndUnitSphere := ⟨EuclideanSpace.single (0:Fin 3) (1:ℝ),by
    rw [Metric.mem_sphere,dist_zero_right,PiLp.norm_single,Real.norm_eq_abs,abs_one]⟩
  have hTail : ∀ q ∈ range (H.actualSphereChart hR), q.val ∈ endTail H.selectedEnd.ι H.R := by
    rintro _ ⟨v,rfl⟩
    exact ⟨r • v.val,by change H.R < ‖r • v.val‖; rw [H.actualSphereRadius_eq hR]; exact hR,(H.actualSphereChart_val hR v).symm⟩
  have hCut : range (H.actualSphereChart hR) ⊆ H.cutInExterior := by
    intro p hp
    obtain ⟨u,hu,he⟩ := hTail p hp
    have hw := H.selectedEnd.sameCut (H.beyond_original_radius.trans hu)
    exact ⟨H.selectedEnd.cutChart u,hw.symm.trans he⟩
  exact ⟨r,hs,hR,isCompact_range (H.actualSphereChart_continuous hR),
    ⟨H.actualSphereChart hR a,mem_range_self a⟩,hCut,hTail,hGood.1,hTube r h₀⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_selected_comparison_sphere_full_receipt
