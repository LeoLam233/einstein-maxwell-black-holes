import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Compactness.Compact

/-! The boundary index labels actual different angular carriers. A
component's native chart is installed unchanged on its own open piece
of the disjoint angular body, with the resulting local inclusion and
reader smooth in exactly these coordinates. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {I E : Type*} {C : I→Type*} [∀i,TopologicalSpace (C i)] [∀i,Nonempty (C i)]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [∀i,ChartedSpace E (C i)]

def actualAngularComponentRoom (i : I) : OpenPartialHomeomorph (C i) (Σj,C j) :=
  (Topology.IsOpenEmbedding.sigmaMk (i:=i)).toOpenPartialHomeomorph (Sigma.mk i)

theorem actualAngularComponentRoom_apply (i : I) (y : C i) :
    actualAngularComponentRoom i y=⟨i,y⟩ :=
  congrFun ((Topology.IsOpenEmbedding.sigmaMk (i:=i)).toOpenPartialHomeomorph_apply (Sigma.mk i)) y

theorem actualAngularComponentRoom_source (i : I) :
    (actualAngularComponentRoom (C:=C) i).source=univ :=
  (Topology.IsOpenEmbedding.sigmaMk (i:=i)).toOpenPartialHomeomorph_source _

theorem actualAngularComponentRoom_symm_apply (i : I) (y : C i) :
    (actualAngularComponentRoom (C:=C) i).symm ⟨i,y⟩=y := by
  rw [←actualAngularComponentRoom_apply i y]
  exact (actualAngularComponentRoom i).left_inv
    ((actualAngularComponentRoom_source (C:=C) i).symm ▸ mem_univ y)

def nativeActualDisjointFiniteAngularChart (p : Σi,C i) :
    OpenPartialHomeomorph (Σi,C i) E :=
  (actualAngularComponentRoom p.1).symm.trans (chartAt E p.2)

theorem nativeActualDisjointFiniteAngularChart_source_at_center (p : Σi,C i) :
    p∈(nativeActualDisjointFiniteAngularChart (E:=E) p).source := by
  rcases p with ⟨i,q⟩
  change ⟨i,q⟩∈ (actualAngularComponentRoom i).target ∩
    (actualAngularComponentRoom i).symm ⁻¹' (chartAt E q).source
  refine ⟨?_,?_⟩
  · rw [←actualAngularComponentRoom_apply i q]
    exact (actualAngularComponentRoom i).map_source
      ((actualAngularComponentRoom_source (C:=C) i).symm ▸ mem_univ q)
  · change (actualAngularComponentRoom i).symm ⟨i,q⟩∈(chartAt E q).source
    rw [actualAngularComponentRoom_symm_apply]
    exact mem_chart_source E q

@[instance_reducible] def nativeActualDisjointFiniteAngularChartedSpace : ChartedSpace E (Σi,C i) where
  atlas := range (nativeActualDisjointFiniteAngularChart (E:=E))
  chartAt := nativeActualDisjointFiniteAngularChart
  mem_chart_source := nativeActualDisjointFiniteAngularChart_source_at_center
  chart_mem_atlas := fun x=>mem_range_self x

theorem the_sigma_charts_read_exactly_the_original_angular_model_point
    (i : I) (x y : C i) :
    letI : ChartedSpace E (Σj,C j) := nativeActualDisjointFiniteAngularChartedSpace (C:=C) (E:=E)
    chartAt E (⟨i,x⟩ : Σj,C j) ⟨i,y⟩=chartAt E x y := by
  change chartAt E x ((actualAngularComponentRoom i).symm ⟨i,y⟩)=chartAt E x y
  rw [actualAngularComponentRoom_symm_apply]

theorem the_sigma_chart_target_is_literally_that_of_its_own_old_angle
    (i : I) (x : C i) :
    letI : ChartedSpace E (Σj,C j) := nativeActualDisjointFiniteAngularChartedSpace (C:=C) (E:=E)
    (chartAt E (⟨i,x⟩ : Σj,C j)).target=(chartAt E x).target := by
  change ((actualAngularComponentRoom i).symm.trans (chartAt E x)).target=_
  rw [OpenPartialHomeomorph.trans_target]
  change (chartAt E x).target∩ (chartAt E x).symm ⁻¹' (actualAngularComponentRoom i).source=_
  rw [actualAngularComponentRoom_source,preimage_univ,inter_univ]

theorem the_native_inverse_of_the_actual_sigma_chart_keeps_its_own_angular_label
    (i : I) (x : C i) (y : E) :
    letI : ChartedSpace E (Σj,C j) := nativeActualDisjointFiniteAngularChartedSpace (C:=C) (E:=E)
    (chartAt E (⟨i,x⟩ : Σj,C j)).symm y=⟨i,(chartAt E x).symm y⟩ := by
  change actualAngularComponentRoom i ((chartAt E x).symm y)=_
  exact actualAngularComponentRoom_apply _ _

theorem the_inward_room_reader_is_smooth_on_its_actual_open_angular_component
    (i : I)
    (h : ∀p : C i,ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p).symm (chartAt E p).target) :
    letI : ChartedSpace E (Σj,C j) := nativeActualDisjointFiniteAngularChartedSpace (C:=C) (E:=E)
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (actualAngularComponentRoom (C:=C) i).symm
      (actualAngularComponentRoom (C:=C) i).target := by
  letI : ChartedSpace E (Σj,C j) := nativeActualDisjointFiniteAngularChartedSpace (C:=C) (E:=E)
  intro z hz
  let p := (actualAngularComponentRoom (C:=C) i).symm z
  have repr : (⟨i,p⟩ : Σj,C j)=z :=
    (actualAngularComponentRoom_apply i p).symm.trans ((actualAngularComponentRoom i).right_inv hz)
  rw [←repr]
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_iff_source.mpr
  change ContMDiffWithinAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞
    ((actualAngularComponentRoom (C:=C) i).symm ∘ (chartAt E (⟨i,p⟩ : Σj,C j)).symm)
    (range 𝓘(ℝ,E)) (chartAt E (⟨i,p⟩ : Σj,C j) ⟨i,p⟩)
  have e : ((actualAngularComponentRoom (C:=C) i).symm ∘ (chartAt E (⟨i,p⟩ : Σj,C j)).symm)
      = (chartAt E p).symm := by
    funext y
    rw [Function.comp_apply,the_native_inverse_of_the_actual_sigma_chart_keeps_its_own_angular_label,
      actualAngularComponentRoom_symm_apply]
  rw [e,the_sigma_charts_read_exactly_the_original_angular_model_point i p p]
  exact ((h p _ ((chartAt E p).map_source (mem_chart_source E p))).contMDiffAt
    ((chartAt E p).open_target.mem_nhds ((chartAt E p).map_source (mem_chart_source E p)))).contMDiffWithinAt


theorem the_actual_angular_inclusion_is_smooth_in_the_same_sigma_atlas
    (i : I)
    (h : ∀p : C i,ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p) (chartAt E p).source) :
    letI : ChartedSpace E (Σj,C j) := nativeActualDisjointFiniteAngularChartedSpace (C:=C) (E:=E)
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (Sigma.mk i : C i→Σj,C j) := by
  letI : ChartedSpace E (Σj,C j) := nativeActualDisjointFiniteAngularChartedSpace (C:=C) (E:=E)
  intro p
  apply contMDiffAt_iff_target.mpr
  refine ⟨continuous_sigmaMk.continuousAt,?_⟩
  change ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞
    (chartAt E (⟨i,p⟩ : Σj,C j) ∘ Sigma.mk i) p
  have he : chartAt E (⟨i,p⟩ : Σj,C j) ∘ Sigma.mk i = (chartAt E p : C i→E) :=
    funext (fun y => the_sigma_charts_read_exactly_the_original_angular_model_point i p y)
  rw [he]
  exact (h p p (mem_chart_source E p)).contMDiffAt
    ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))

theorem the_unchanged_angular_inverse_writes_smoothly_in_the_actual_sigma_atlas
    (i : I) (x : C i)
    (h : ∀p : C i,ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p) (chartAt E p).source)
    (hs : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x).symm (chartAt E x).target) :
    letI : ChartedSpace E (Σj,C j) := nativeActualDisjointFiniteAngularChartedSpace (C:=C) (E:=E)
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E (⟨i,x⟩ : Σj,C j)).symm
      (chartAt E (⟨i,x⟩ : Σj,C j)).target := by
  letI : ChartedSpace E (Σj,C j) := nativeActualDisjointFiniteAngularChartedSpace (C:=C) (E:=E)
  change ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E (⟨i,x⟩ : Σj,C j)).symm
    (chartAt E (⟨i,x⟩ : Σj,C j)).target
  rw [the_sigma_chart_target_is_literally_that_of_its_own_old_angle (C:=C) (E:=E) i x]
  have hw : ((chartAt E (⟨i,x⟩ : Σj,C j)).symm : E→(Σj,C j)) =
      Sigma.mk i ∘ (chartAt E x).symm :=
    funext (the_native_inverse_of_the_actual_sigma_chart_keeps_its_own_angular_label i x)
  rw [hw]
  exact (the_actual_angular_inclusion_is_smooth_in_the_same_sigma_atlas i h).comp_contMDiffOn hs

omit [∀i,Nonempty (C i)] [NormedAddCommGroup E] [NormedSpace ℝ E] [∀i,ChartedSpace E (C i)] in
theorem the_finite_body_of_its_actual_compact_angular_components_is_compact
    [Finite I] [∀i,CompactSpace (C i)] : IsCompact (univ : Set (Σj,C j)) := by
  rw [← show (⋃i:I,range (Sigma.mk i) : Set (Σj,C j))=univ from by
    ext p
    rcases p with ⟨i,y⟩
    simp only [mem_iUnion,mem_range,mem_univ,iff_true]
    exact ⟨i,y,rfl⟩]
  exact isCompact_iUnion (fun _ => isCompact_range continuous_sigmaMk)

#print axioms the_sigma_chart_target_is_literally_that_of_its_own_old_angle
#print axioms the_unchanged_angular_inverse_writes_smoothly_in_the_actual_sigma_atlas
#print axioms the_finite_body_of_its_actual_compact_angular_components_is_compact
#print axioms the_inward_room_reader_is_smooth_on_its_actual_open_angular_component
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
