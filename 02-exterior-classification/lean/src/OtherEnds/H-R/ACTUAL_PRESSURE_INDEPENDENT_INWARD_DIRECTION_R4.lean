import TOD6_OTHER_END_ACTUAL_INTRINSIC_WRITTEN_PRESSURE_CAP_ALL_RAYS_R4
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section

/-- Direction used to read a local room is allowed to vary. The value
on an original label is independent of both the defining functions
and the chosen inward test direction. -/
theorem other_end_actual_written_inward_pressure_independent_of_local_direction
    {M : Type*} [TopologicalSpace M]
    (j : SpaceModel → M) (x e d : SpaceModel) (L : Filter M)
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (U : SpaceModel → SpaceModel)
    (hj : ContinuousAt j x) (s t : ℝ)
    (hs : OtherEndWrittenInwardPressureAt j x e L I U s)
    (ht : OtherEndWrittenInwardPressureAt j x d L I U t) : s = t := by
  obtain ⟨A,f,g,hA,hS,h0F,h0G,hF,hG,hFe,hGe,hs,hs'⟩ := hs
  obtain ⟨B,a,b,hB,hT,h0A,h0B,hDA,hDB,hAe,hBe,ht,ht'⟩ := ht
  have hEq := other_end_actual_same_label_reads_equivalent_signed_tests j x A B
    (fun y => 0 < f y ∧ 0 < g y) (fun y => 0 < a y ∧ 0 < b y)
    hj (hA.trans hB.symm) hS hT
  have h := other_end_actual_same_sector_written_pressures_allow_coincident_cut_rays I U f g a b
    x e d hF hG hDA hDB h0F h0G h0A h0B hEq hFe hGe hAe hBe (hs.symm.trans hs')
  exact hs.trans (h.symm.trans ht.symm)

end
end EMClassification
#print axioms EMClassification.other_end_actual_written_inward_pressure_independent_of_local_direction
