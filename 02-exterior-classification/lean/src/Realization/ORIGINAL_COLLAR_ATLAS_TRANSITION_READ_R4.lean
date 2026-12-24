import TOD2_REALIZATION_ORIGINAL_COLLAR_GLUING_ATLAS_R3

/-! In the glued atlas the exterior/collar change is *exactly*
the original given smooth overlap map e (or its inverse). All
collar points outside that open source keep their original tag. -/
namespace EMClassification.ConverseGlue
open Set Function Topology
noncomputable section
set_option autoImplicit false
variable {E X I:Type*} {C:I→Type*} [TopologicalSpace E] [TopologicalSpace X]
variable [∀i,TopologicalSpace (C i)] [ChartedSpace E X] [∀i,ChartedSpace E (C i)]

theorem installed_open_chart_source_has_same_local_origin
    {Y Z:Type*} [TopologicalSpace Y] [TopologicalSpace Z] [ChartedSpace E Y]
    (f:Y→Z) (h:IsOpenEmbedding f) (p:Y) (x:Z)
    (hx:x∈(installedOpenChart (E:=E) f h p).source) :
    ∃ y∈(chartAt E p).source,f y=x ∧
      installedOpenChart (E:=E) f h p x=chartAt E p y := by
  let _ : Nonempty Y := ⟨p⟩
  let P := h.toOpenPartialHomeomorph f
  change x∈(P.symm.trans (chartAt E p)).source at hx
  rw [OpenPartialHomeomorph.trans_source] at hx
  refine ⟨P.symm x,hx.2,?_,rfl⟩
  exact ((congr_fun (h.toOpenPartialHomeomorph_apply f) (P.symm x)).symm).trans (P.right_inv hx.1)

theorem installed_open_chart_inverse_at_old_coordinates
    {Y Z:Type*} [TopologicalSpace Y] [TopologicalSpace Z] [ChartedSpace E Y]
    (f:Y→Z) (h:IsOpenEmbedding f) (p:Y) (z:E) (hz:z∈(chartAt E p).target) :
    (installedOpenChart (E:=E) f h p).symm z=f ((chartAt E p).symm z) := by
  let y := (chartAt E p).symm z
  have hy:y∈(chartAt E p).source := (chartAt E p).map_target hz
  obtain ⟨H,read⟩ := installedOpenChart_at_embed (E:=E) f h p y hy
  change installedOpenChart (E:=E) f h p (f y)=chartAt E p ((chartAt E p).symm z) at read
  rw [(chartAt E p).right_inv hz] at read
  have einv := (installedOpenChart (E:=E) f h p).left_inv H
  rwa [read] at einv

theorem original_glued_cross_to_collar_coordinate_read
    (e:∀i,OpenPartialHomeomorph (C i) X) (i:I) (p:X) (q:C i) (z:E)
    (hz:z∈(chartAt E p).target)
    (ho:(exteriorInstalledChart (E:=E) e p).symm z∈(collarInstalledChart (E:=E) e i q).source) :
    let x := (chartAt E p).symm z
    x∈(e i).target ∧ (e i).symm x∈(chartAt E q).source ∧
      collarInstalledChart (E:=E) e i q ((exteriorInstalledChart (E:=E) e p).symm z)=
        chartAt E q ((e i).symm x) := by
  let x := (chartAt E p).symm z
  have w : (exteriorInstalledChart (E:=E) e p).symm z=exteriorIncl e x :=
    installed_open_chart_inverse_at_old_coordinates (exteriorIncl e) (original_exterior_openEmbedding e) p z hz
  rw [w] at ho
  obtain ⟨c,hc,equal,R⟩ := installed_open_chart_source_has_same_local_origin (E:=E)
      (collarIncl e i) (original_collar_openEmbedding e i) q (exteriorIncl e x) ho
  have M : c∈(e i).source := by
    by_contra a
    rw [collarIncl_beyond e i c a] at equal
    simp [exteriorIncl] at equal
  rw [collarIncl_agrees e i c M] at equal
  have same := exteriorIncl_injective e equal
  have T : x∈(e i).target := same ▸ (e i).map_source M
  have C : (e i).symm x=c := same ▸ (e i).left_inv M
  change x∈_∧_∧_
  rw [w,C]
  exact ⟨T,hc,R⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.installed_open_chart_source_has_same_local_origin
#print axioms EMClassification.ConverseGlue.installed_open_chart_inverse_at_old_coordinates
#print axioms EMClassification.ConverseGlue.original_glued_cross_to_collar_coordinate_read
