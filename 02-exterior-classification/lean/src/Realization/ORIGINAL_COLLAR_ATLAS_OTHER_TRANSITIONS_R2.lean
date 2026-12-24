import TOD2_REALIZATION_ORIGINAL_COLLAR_ATLAS_TRANSITION_READ_R4

/-! Exact opposite and same-piece transitions needed by the
true attached exterior atlas, not an assumed second list of
functions between collar tags. -/
namespace EMClassification.ConverseGlue
open Set Function Topology
noncomputable section
set_option autoImplicit false
variable {E X I:Type*} {C:I→Type*} [TopologicalSpace E] [TopologicalSpace X]
variable [∀i,TopologicalSpace (C i)] [ChartedSpace E X] [∀i,ChartedSpace E (C i)]

theorem original_glued_cross_from_collar_coordinate_read
    (e:∀i,OpenPartialHomeomorph (C i) X) (i:I) (p:X) (q:C i) (z:E)
    (hz:z∈(chartAt E q).target)
    (ho:(collarInstalledChart (E:=E) e i q).symm z∈(exteriorInstalledChart (E:=E) e p).source) :
    let c := (chartAt E q).symm z
    c∈(e i).source ∧ e i c∈(chartAt E p).source ∧
      exteriorInstalledChart (E:=E) e p ((collarInstalledChart (E:=E) e i q).symm z)=
        chartAt E p (e i c) := by
  let c := (chartAt E q).symm z
  have here : (collarInstalledChart (E:=E) e i q).symm z=collarIncl e i c :=
    installed_open_chart_inverse_at_old_coordinates (E:=E) (collarIncl e i)
      (original_collar_openEmbedding e i) q z hz
  rw [here] at ho
  obtain ⟨x,hx,R,A⟩ := installed_open_chart_source_has_same_local_origin (E:=E)
      (exteriorIncl e) (original_exterior_openEmbedding e) p (collarIncl e i c) ho
  have hs : c∈(e i).source := by
    by_contra n
    rw [collarIncl_beyond e i c n] at R
    simp [exteriorIncl] at R
  rw [collarIncl_agrees e i c hs] at R
  have eq : x=e i c := exteriorIncl_injective e R
  change c∈_∧_∧_
  rw [here]
  exact ⟨hs,eq ▸ hx,A.trans (congrArg (chartAt E p) eq)⟩

omit [∀i,ChartedSpace E (C i)] in
theorem original_glued_exterior_self_transition
    (e:∀i,OpenPartialHomeomorph (C i) X) (p q:X) (z:E)
    (hz:z∈(chartAt E p).target)
    (ho:(exteriorInstalledChart (E:=E) e p).symm z∈(exteriorInstalledChart (E:=E) e q).source) :
    (chartAt E p).symm z∈(chartAt E q).source ∧
      exteriorInstalledChart (E:=E) e q ((exteriorInstalledChart (E:=E) e p).symm z)=
        chartAt E q ((chartAt E p).symm z) := by
  have here : (exteriorInstalledChart (E:=E) e p).symm z=exteriorIncl e ((chartAt E p).symm z) :=
    installed_open_chart_inverse_at_old_coordinates (E:=E) (exteriorIncl e)
    (original_exterior_openEmbedding e) p z hz
  rw [here] at ho ⊢
  obtain ⟨x,hx,R,A⟩ := installed_open_chart_source_has_same_local_origin (E:=E)
    (exteriorIncl e) (original_exterior_openEmbedding e) q (exteriorIncl e ((chartAt E p).symm z)) ho
  have eq := exteriorIncl_injective e R
  exact ⟨eq ▸ hx,A.trans (congrArg (chartAt E q) eq)⟩

omit [ChartedSpace E X] in
theorem original_glued_one_collar_self_transition
    (e:∀i,OpenPartialHomeomorph (C i) X) (i:I) (p q:C i) (z:E)
    (hz:z∈(chartAt E p).target)
    (ho:(collarInstalledChart (E:=E) e i p).symm z∈(collarInstalledChart (E:=E) e i q).source) :
    (chartAt E p).symm z∈(chartAt E q).source ∧
      collarInstalledChart (E:=E) e i q ((collarInstalledChart (E:=E) e i p).symm z)=
        chartAt E q ((chartAt E p).symm z) := by
  have here : (collarInstalledChart (E:=E) e i p).symm z=collarIncl e i ((chartAt E p).symm z) :=
    installed_open_chart_inverse_at_old_coordinates (E:=E) (collarIncl e i)
    (original_collar_openEmbedding e i) p z hz
  rw [here] at ho ⊢
  obtain ⟨x,hx,R,A⟩ := installed_open_chart_source_has_same_local_origin (E:=E)
    (collarIncl e i) (original_collar_openEmbedding e i) q (collarIncl e i ((chartAt E p).symm z)) ho
  have eq := collarIncl_injective e i R
  exact ⟨eq ▸ hx,A.trans (congrArg (chartAt E q) eq)⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_glued_cross_from_collar_coordinate_read
#print axioms EMClassification.ConverseGlue.original_glued_exterior_self_transition
#print axioms EMClassification.ConverseGlue.original_glued_one_collar_self_transition
