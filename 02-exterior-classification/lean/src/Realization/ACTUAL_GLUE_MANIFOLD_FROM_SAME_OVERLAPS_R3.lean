import TOD2_REALIZATION_ORIGINAL_COLLAR_ATLAS_DISTINCT_TRANSITION_R2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Smoothness of the actual glued atlas follows from the same two
signed overlaps. No new gluing map is chosen at the seams. -/
namespace EMClassification.ConverseGlue
open Set Function Topology
open scoped Manifold ContDiff
noncomputable section
set_option autoImplicit false
variable {E X I:Type*} {C:I→Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [∀i,TopologicalSpace (C i)] [ChartedSpace E X] [∀i,ChartedSpace E (C i)]

omit [NormedSpace ℝ E] in
private theorem original_installed_coordinate_target_to_old
    {Y Z:Type*} [TopologicalSpace Y] [TopologicalSpace Z] [ChartedSpace E Y]
    (f:Y→Z) (h:IsOpenEmbedding f) (p:Y) (z:E)
    (hz:z∈(installedOpenChart (E:=E) f h p).target) : z∈(chartAt E p).target := by
  let _ : Nonempty Y := ⟨p⟩
  let P := h.toOpenPartialHomeomorph f
  change z∈((chartAt E p).symm.trans P).source at hz
  rw [OpenPartialHomeomorph.trans_source] at hz
  exact hz.1

private theorem original_installed_transition_is_smooth_of_reading
    {U V Z:Type*} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace Z]
    [ChartedSpace E U] [ChartedSpace E V]
    [IsManifold (modelWithCornersSelf ℝ E) ∞ U] [IsManifold (modelWithCornersSelf ℝ E) ∞ V]
    (p:U) (q:V) (a b:OpenPartialHomeomorph Z E) (T:Set U) (f:U→V)
    (H:ContMDiffOn (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) ∞ f T)
    (R:∀ z∈(a.symm.trans b).source,z∈(chartAt E p).target ∧
      (chartAt E p).symm z∈T ∧ f ((chartAt E p).symm z)∈(chartAt E q).source ∧
      b (a.symm z)=chartAt E q (f ((chartAt E p).symm z))) :
    ContDiffOn ℝ ∞ (a.symm.trans b) (a.symm.trans b).source := by
  let S := (a.symm.trans b).source
  let M := modelWithCornersSelf ℝ E
  have ap : ContMDiffOn M M ∞ (chartAt E p).symm S :=
    (contMDiffOn_chart_symm (I:=M) (x:=p)).mono (fun z hz=>(R z hz).1)
  have ft : MapsTo (chartAt E p).symm S T := fun z hz=>(R z hz).2.1
  have W : ContMDiffOn M M ∞ (f ∘ (chartAt E p).symm) S := H.comp ap ft
  have V : MapsTo (f ∘ (chartAt E p).symm) S (chartAt E q).source := fun z hz=>(R z hz).2.2.1
  have W' : ContDiffOn ℝ ∞ ((chartAt E q) ∘ f ∘ (chartAt E p).symm) S :=
    ((contMDiffOn_chart (I:=M) (x:=q)).comp W V).contDiffOn
  apply W'.congr
  intro z hz
  exact (R z hz).2.2.2

set_option maxHeartbeats 900000 in
theorem original_glued_actual_smooth_manifold
    [IsManifold (modelWithCornersSelf ℝ E) ∞ X]
    [∀i,IsManifold (modelWithCornersSelf ℝ E) ∞ (C i)]
    (e:∀i,OpenPartialHomeomorph (C i) X)
    (F:∀i,ContMDiffOn (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) ∞ (e i) (e i).source)
    (B:∀i,ContMDiffOn (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) ∞ (e i).symm (e i).target) :
    let _ : ChartedSpace E (Space e) := originalGluedChartedSpace e
    IsManifold (modelWithCornersSelf ℝ E) ∞ (Space e) := by
  let _ : ChartedSpace E (Space e) := originalGluedChartedSpace e
  let M := modelWithCornersSelf ℝ E
  classical
  apply isManifold_of_contDiffOn M ∞ (Space e)
  have et (p:X) (z:E) (hz:z∈(exteriorInstalledChart (E:=E) e p).target) :
      z∈(chartAt E p).target :=
    original_installed_coordinate_target_to_old (exteriorIncl e) (original_exterior_openEmbedding e) p z hz
  have ct (i:I) (p:C i) (z:E) (hz:z∈(collarInstalledChart (E:=E) e i p).target) :
      z∈(chartAt E p).target :=
    original_installed_coordinate_target_to_old (collarIncl e i) (original_collar_openEmbedding e i) p z hz
  intro a b ha hb
  simp only [M,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.id_comp,Function.comp_id,range_id,preimage_id,inter_univ]
  change a∈range (exteriorInstalledChart (E:=E) e)∪
    range (fun c:Σ i,C i=>collarInstalledChart (E:=E) e c.1 c.2) at ha
  change b∈range (exteriorInstalledChart (E:=E) e)∪
    range (fun c:Σ i,C i=>collarInstalledChart (E:=E) e c.1 c.2) at hb
  have Uid : ContMDiffOn M M ∞ (id:X→X) univ := contMDiff_id.contMDiffOn
  have Uic (i:I) : ContMDiffOn M M ∞ (id:C i→C i) univ := contMDiff_id.contMDiffOn
  rcases ha with ⟨p,rfl⟩|⟨⟨i,p⟩,rfl⟩
  · rcases hb with ⟨q,rfl⟩|⟨⟨j,q⟩,rfl⟩
    · apply original_installed_transition_is_smooth_of_reading p q _ _ univ id Uid
      intro z hz
      rw [OpenPartialHomeomorph.trans_source] at hz
      have w := et p z hz.1
      obtain ⟨H,T⟩ := original_glued_exterior_self_transition e p q z w hz.2
      exact ⟨w,mem_univ _,H,T⟩
    · apply original_installed_transition_is_smooth_of_reading p q _ _ (e j).target (e j).symm (B j)
      intro z hz
      rw [OpenPartialHomeomorph.trans_source] at hz
      have w := et p z hz.1
      obtain ⟨H,K,T⟩ := original_glued_cross_to_collar_coordinate_read e j p q z w hz.2
      exact ⟨w,H,K,T⟩
  · rcases hb with ⟨q,rfl⟩|⟨⟨j,q⟩,rfl⟩
    · apply original_installed_transition_is_smooth_of_reading p q _ _ (e i).source (e i) (F i)
      intro z hz
      rw [OpenPartialHomeomorph.trans_source] at hz
      have w := ct i p z hz.1
      obtain ⟨H,K,T⟩ := original_glued_cross_from_collar_coordinate_read e i q p z w hz.2
      exact ⟨w,H,K,T⟩
    · by_cases J:i=j
      · subst j
        apply original_installed_transition_is_smooth_of_reading p q _ _ univ id (Uic i)
        intro z hz
        rw [OpenPartialHomeomorph.trans_source] at hz
        have w := ct i p z hz.1
        obtain ⟨H,T⟩ := original_glued_one_collar_self_transition e i p q z w hz.2
        exact ⟨w,mem_univ _,H,T⟩
      · let T := (e i).source ∩ (e i) ⁻¹' (e j).target
        have H : ContMDiffOn M M ∞ ((e j).symm ∘ e i) T :=
          (B j).comp ((F i).mono inter_subset_left) (fun z hz=>hz.2)
        apply original_installed_transition_is_smooth_of_reading p q _ _ T ((e j).symm ∘ e i) H
        intro z hz
        rw [OpenPartialHomeomorph.trans_source] at hz
        have w := ct i p z hz.1
        obtain ⟨S,U,V,W⟩ := original_glued_distinct_collar_transition_reads_same_exterior e i j J p q z w hz.2
        exact ⟨w,⟨S,U⟩,V,W⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_glued_actual_smooth_manifold
