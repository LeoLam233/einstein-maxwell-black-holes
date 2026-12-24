import TOD2_REALIZATION_ORIGINAL_COLLAR_ATLAS_OTHER_TRANSITIONS_R2

/-! Two physically different signed collars overlap only through
the very same original exterior point. The coordinate change is
the actual composition of the two exterior identifications. -/
namespace EMClassification.ConverseGlue
open Set Function Topology
noncomputable section
set_option autoImplicit false
variable {E X I:Type*} {C:I→Type*} [TopologicalSpace E] [TopologicalSpace X]
variable [∀i,TopologicalSpace (C i)] [ChartedSpace E X] [∀i,ChartedSpace E (C i)]

omit [TopologicalSpace E] [ChartedSpace E X] [∀i,ChartedSpace E (C i)] in
theorem original_distinct_collars_same_actual_exterior
    (e:∀i,OpenPartialHomeomorph (C i) X) (i j:I) (sep:i≠j) (c:C i) (d:C j)
    (same:collarIncl e i c=collarIncl e j d) :
    c∈(e i).source ∧ d∈(e j).source ∧ e i c=e j d := by
  by_cases ci:c∈(e i).source
  · by_cases dj:d∈(e j).source
    · exact ⟨ci,dj,exteriorIncl_injective e (by rwa [collarIncl_agrees e i c ci,
        collarIncl_agrees e j d dj] at same)⟩
    · rw [collarIncl_agrees e i c ci,collarIncl_beyond e j d dj] at same
      simp [exteriorIncl] at same
  · by_cases dj:d∈(e j).source
    · rw [collarIncl_beyond e i c ci,collarIncl_agrees e j d dj] at same
      simp [exteriorIncl] at same
    · rw [collarIncl_beyond e i c ci,collarIncl_beyond e j d dj] at same
      exact False.elim (sep (congrArg Sigma.fst (Sum.inr.inj same)))

omit [ChartedSpace E X] in
theorem original_glued_distinct_collar_transition_reads_same_exterior
    (e:∀i,OpenPartialHomeomorph (C i) X) (i j:I) (sep:i≠j) (p:C i) (q:C j) (z:E)
    (hz:z∈(chartAt E p).target)
    (ho:(collarInstalledChart (E:=E) e i p).symm z∈(collarInstalledChart (E:=E) e j q).source) :
    let c := (chartAt E p).symm z
    let d := (e j).symm (e i c)
    c∈(e i).source ∧ e i c∈(e j).target ∧ d∈(chartAt E q).source ∧
      collarInstalledChart (E:=E) e j q ((collarInstalledChart (E:=E) e i p).symm z)=
        chartAt E q d := by
  let c := (chartAt E p).symm z
  have here : (collarInstalledChart (E:=E) e i p).symm z=collarIncl e i c :=
    installed_open_chart_inverse_at_old_coordinates (E:=E) (collarIncl e i)
      (original_collar_openEmbedding e i) p z hz
  rw [here] at ho
  obtain ⟨d,ds,join,read⟩ := installed_open_chart_source_has_same_local_origin (E:=E)
    (collarIncl e j) (original_collar_openEmbedding e j) q (collarIncl e i c) ho
  obtain ⟨ci,dj,cd⟩ := original_distinct_collars_same_actual_exterior e i j sep c d join.symm
  have et : e i c∈(e j).target := cd ▸ (e j).map_source dj
  have de : (e j).symm (e i c)=d := by rw [cd,(e j).left_inv dj]
  change c∈(e i).source ∧ e i c∈(e j).target ∧ (e j).symm (e i c)∈(chartAt E q).source ∧ _
  rw [de,here]
  exact ⟨ci,et,ds,read⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_distinct_collars_same_actual_exterior
#print axioms EMClassification.ConverseGlue.original_glued_distinct_collar_transition_reads_same_exterior
