import TOD2_REALIZATION_ORIGINAL_OPEN_COLLAR_GLUING_TOPOLOGY_R6
import Mathlib.Geometry.Manifold.ChartedSpace

/-! The atlas on the glued space uses the *same* original
exterior and root-collar charts. A point in the exterior overlap
cannot acquire an independent second manifold chart label. -/
namespace EMClassification.ConverseGlue
open Set Function Topology
noncomputable section
set_option autoImplicit false
variable {E X I:Type*} {C:I→Type*} [TopologicalSpace E] [TopologicalSpace X]
variable [∀i,TopologicalSpace (C i)] [ChartedSpace E X] [∀i,ChartedSpace E (C i)]

def installedOpenChart {Y Z:Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [ChartedSpace E Y] (f:Y→Z) (h:IsOpenEmbedding f) (x:Y) :
    OpenPartialHomeomorph Z E := by
  letI : Nonempty Y := ⟨x⟩
  exact (h.toOpenPartialHomeomorph f).symm.trans (chartAt E x)

theorem installedOpenChart_at_embed {Y Z:Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [ChartedSpace E Y] (f:Y→Z) (h:IsOpenEmbedding f) (x y:Y) (hy:y∈(chartAt E x).source) :
    f y∈(installedOpenChart (E:=E) f h x).source ∧ installedOpenChart (E:=E) f h x (f y)=chartAt E x y := by
  let _ : Nonempty Y := ⟨x⟩
  let P := h.toOpenPartialHomeomorph f
  have p : P y=f y := congr_fun (h.toOpenPartialHomeomorph_apply f) y
  have ys : y∈P.source := Set.mem_univ _
  have ft : f y∈P.target := p ▸ P.map_source ys
  have left : P.symm (f y)=y := p ▸ P.left_inv ys
  change f y∈(P.symm.trans (chartAt E x)).source ∧ chartAt E x (P.symm (f y))=chartAt E x y
  constructor
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨ft,show P.symm (f y)∈(chartAt E x).source from left.symm ▸ hy⟩
  · rw [left]

def exteriorInstalledChart (e:∀i,OpenPartialHomeomorph (C i) X) (x:X) :
    OpenPartialHomeomorph (Space e) E :=
  installedOpenChart (exteriorIncl e) (original_exterior_openEmbedding e) x

def collarInstalledChart (e:∀i,OpenPartialHomeomorph (C i) X) (i:I) (x:C i) :
    OpenPartialHomeomorph (Space e) E :=
  installedOpenChart (collarIncl e i) (original_collar_openEmbedding e i) x

def originalGluedPreferredChart (e:∀i,OpenPartialHomeomorph (C i) X) :
    Space e → OpenPartialHomeomorph (Space e) E
  | Sum.inl x => exteriorInstalledChart e x
  | Sum.inr c => collarInstalledChart e c.1 c.2.val

@[instance_reducible] def originalGluedChartedSpace (e:∀i,OpenPartialHomeomorph (C i) X) :
    ChartedSpace E (Space e) where
  atlas := range (exteriorInstalledChart e) ∪
    range (fun c:Σ i,C i=>collarInstalledChart e c.1 c.2)
  chartAt := originalGluedPreferredChart e
  mem_chart_source := by
    rintro (x|⟨i,⟨c,hc⟩⟩)
    · exact (installedOpenChart_at_embed (E:=E) (exteriorIncl e) (original_exterior_openEmbedding e) x x
        (mem_chart_source E x)).1
    · change Sum.inr ⟨i,⟨c,hc⟩⟩∈(collarInstalledChart e i c).source
      rw [←collarIncl_beyond e i c hc]
      exact (installedOpenChart_at_embed (E:=E) (collarIncl e i) (original_collar_openEmbedding e i) c c
        (mem_chart_source E c)).1
  chart_mem_atlas := by
    rintro (x|⟨i,⟨c,hc⟩⟩)
    · exact Or.inl ⟨x,rfl⟩
    · exact Or.inr ⟨⟨i,c⟩,rfl⟩

omit [ChartedSpace E X] in
theorem original_glued_collar_chart_reads_overlap
    (e:∀i,OpenPartialHomeomorph (C i) X) (i:I) (p c:C i)
    (ho:c∈(e i).source) (hc:c∈(chartAt E p).source) :
    exteriorIncl e (e i c)∈(collarInstalledChart (E:=E) e i p).source ∧
    collarInstalledChart (E:=E) e i p (exteriorIncl e (e i c))=chartAt E p c := by
  rw [←collarIncl_agrees e i c ho]
  exact installedOpenChart_at_embed (E:=E) (collarIncl e i) (original_collar_openEmbedding e i) p c hc

omit [∀i,ChartedSpace E (C i)] in
theorem original_glued_exterior_chart_reads_overlap
    (e:∀i,OpenPartialHomeomorph (C i) X) (i:I) (p:X) (c:C i)
    (ho:c∈(e i).source) (hc:e i c∈(chartAt E p).source) :
    collarIncl e i c∈(exteriorInstalledChart (E:=E) e p).source ∧
    exteriorInstalledChart (E:=E) e p (collarIncl e i c)=chartAt E p (e i c) := by
  rw [collarIncl_agrees e i c ho]
  exact installedOpenChart_at_embed (E:=E) (exteriorIncl e) (original_exterior_openEmbedding e) p (e i c) hc

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.installedOpenChart_at_embed
#print axioms EMClassification.ConverseGlue.originalGluedChartedSpace
#print axioms EMClassification.ConverseGlue.original_glued_collar_chart_reads_overlap
#print axioms EMClassification.ConverseGlue.original_glued_exterior_chart_reads_overlap
