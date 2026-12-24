import TOD2_REALIZATION_ACTUAL_GLUE_PUBLISHED_INCLUSIONS_TRUE_DIFFERENTIAL
import TOD2_REALIZATION_ACTUAL_GLUE_BUNDLED_METRIC_AND_FARADAY_R2

/-! The overlap cocycle for covariant descent is the chain rule of
the true original installed gluing maps in the same atlas. -/
namespace EMClassification.ConverseGlue
open Set Function Filter Topology
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

variable {X I E:Type*} {C:I→Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [∀i,TopologicalSpace (C i)] [∀i,ChartedSpace E (C i)]

theorem original_actual_glued_tangent_cocycle_from_written_transition
    [IsManifold (modelWithCornersSelf ℝ E) ∞ X] [∀i,IsManifold (modelWithCornersSelf ℝ E) ∞ (C i)]
    (L:E≃L[ℝ]SpaceTimeModel) (e:∀i,OpenPartialHomeomorph (C i) X)
    (smooth:let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
      IsManifold (modelWithCornersSelf ℝ E) ∞ (Space e)) :
    let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
    let _ : ChartedSpace SpaceTimeModel X:=actualLinearReceivingChartedSpace L
    let _ : ∀i,ChartedSpace SpaceTimeModel (C i):=fun _=>actualLinearReceivingChartedSpace L
    let _ : ChartedSpace SpaceTimeModel (Space e):=actualLinearReceivingChartedSpace L
    (∀i,ContMDiffOn STModel STModel ∞ (e i) (e i).source) →
    ∃ (Jx:X→SpaceTimeModel≃L[ℝ]SpaceTimeModel)
      (Jc:∀i,C i→SpaceTimeModel≃L[ℝ]SpaceTimeModel),
      (∀x,(Jx x).toContinuousLinearMap=mfderiv STModel STModel (exteriorIncl e) x) ∧
      (∀i c,(Jc i c).toContinuousLinearMap=mfderiv STModel STModel (collarIncl e i) c) ∧
      ∀i c,c∈(e i).source→∀u:SpaceTimeModel,
        Jc i c u=Jx (e i c) (mfderiv STModel STModel (e i) c u) := by
  let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
  let _ : IsManifold (modelWithCornersSelf ℝ E) ∞ (Space e):=smooth
  let _ : ChartedSpace SpaceTimeModel X:=actualLinearReceivingChartedSpace L
  let _ : ∀i,ChartedSpace SpaceTimeModel (C i):=fun _=>actualLinearReceivingChartedSpace L
  let _ : ChartedSpace SpaceTimeModel (Space e):=actualLinearReceivingChartedSpace L
  change (∀i,ContMDiffOn STModel STModel ∞ (e i) (e i).source) → _
  intro T
  have E (x:X) := original_installed_published_embedding_tangent_equiv L (exteriorIncl e)
    (original_exterior_openEmbedding e) x (Or.inl ⟨x,rfl⟩)
  have C₀ (i:I) (c:C i) := original_installed_published_embedding_tangent_equiv L (collarIncl e i)
    (original_collar_openEmbedding e i) c (Or.inr ⟨⟨i,c⟩,rfl⟩)
  choose Jx JxEq _JxInv using fun x=> (E x).2
  choose Jc JcEq _JcInv using fun i c=> (C₀ i c).2
  refine ⟨Jx,Jc,JxEq,JcEq,?_⟩
  intro i c hc u
  have D : MDifferentiableAt STModel STModel (e i) c :=
    ((T i).contMDiffAt ((e i).open_source.mem_nhds hc)).mdifferentiableAt (by simp)
  have D₁ : MDifferentiableAt STModel STModel (exteriorIncl e) (e i c) :=
    (E (e i c)).1.mdifferentiableAt (by simp)
  have G : collarIncl e i=ᶠ[𝓝 c](exteriorIncl e∘e i) :=
    ((e i).open_source.eventually_mem hc).mono (fun x hx=>collarIncl_agrees e i x hx)
  have H : mfderiv STModel STModel (collarIncl e i) c=
      (tangentSpaceCast STModel ((exteriorIncl e∘e i) c) (collarIncl e i c)).toContinuousLinearMap ∘L
        mfderiv STModel STModel (exteriorIncl e∘e i) c := G.mfderiv_eq
  have HC : mfderiv STModel STModel (collarIncl e i) c u =
      mfderiv STModel STModel (exteriorIncl e∘e i) c u :=
    congrArg (fun A:SpaceTimeModel→L[ℝ]SpaceTimeModel=>A u) H
  change (Jc i c).toContinuousLinearMap u=
    (Jx (e i c)).toContinuousLinearMap (mfderiv STModel STModel (e i) c u)
  calc
    _ = (show SpaceTimeModel from mfderiv STModel STModel (collarIncl e i) c u) :=
      congrArg (fun A:SpaceTimeModel→L[ℝ]SpaceTimeModel=>A u) (JcEq i c)
    _ = (show SpaceTimeModel from mfderiv STModel STModel (exteriorIncl e∘e i) c u) := HC
    _ = (show SpaceTimeModel from mfderiv STModel STModel (exteriorIncl e) (e i c)
        (mfderiv STModel STModel (e i) c u)) := mfderiv_comp_apply c D₁ D u
    _ = _ := (congrArg (fun A:SpaceTimeModel→L[ℝ]SpaceTimeModel=>
        A (mfderiv STModel STModel (e i) c u)) (JxEq (e i c))).symm

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_glued_tangent_cocycle_from_written_transition
