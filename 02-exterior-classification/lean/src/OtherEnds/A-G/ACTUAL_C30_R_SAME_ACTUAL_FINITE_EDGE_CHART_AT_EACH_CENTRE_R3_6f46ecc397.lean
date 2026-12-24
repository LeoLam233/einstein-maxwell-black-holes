import TOD6_OTHER_END_ACTUAL_C30R_ACTUAL_CENTERED_TWO_ANGLE_ATLAS_USES_THE_NATIVE_ROOM_AT_ITS_OWN_CENTRE_AS_CHART_AT
import TOD6_OTHER_END_ACTUAL_C30R_ONE_TRUE_ORDINARY_SECTION_GRAPH_YIELDS_A_SINGLE_SHRUNK_ANGULAR_CHART_WHOSE_ACTUAL_PHYSICAL_EMBEDDING_AND_ACTUAL_SPACETIME_READERS_ARE_SMOOTH_AT_EVERY_POINT_OF_THEIR_DOMAINS_R4
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.the_same_physical_ordinary_edge_has_its_native_centered_open_chart_as_chartAt_at_every_label
    (H:ClassificationInput (M:=M) (S:=S)) {X:Type*}[TopologicalSpace X](q:X→M)
    (A:(i:X)→OriginalNormalizedSmoothNullLeafRoom H (q i))(e:X→OpenPartialHomeomorph X (ℝ×ℝ))
    (cent:∀x,x∈(e x).source)
    (src:∀i x,x∈(e i).source→((A i).read (q x)).2.1=e i x ∧ ContMDiffAt STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) ∞ (A i).read (q x))
    (tgt:∀i y,y∈(e i).target→ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel ∞ (q∘(e i).symm) y):
    ∃B:ChartedSpace (ℝ×ℝ) X,let _ : ChartedSpace (ℝ×ℝ) X:=B
      IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ X ∧ atlas (ℝ×ℝ) X=range e ∧
        ∀x:X,x∈(chartAt (ℝ×ℝ) x).source ∧ chartAt (ℝ×ℝ) x=e x:=by
  apply the_actual_centered_angle_atlas_can_install_exactly_its_own_native_chart_at_each_original_label e cent
  intro i j y hy
  have hi:y∈(e i).target:=hy.1
  have hj:(e i).symm y∈(e j).source:=hy.2
  let Q:=q∘(e i).symm
  let f:=fun y:ℝ×ℝ=>((A j).read (Q y)).2.1
  have c:ContinuousAt (e i).symm y:=(e i).symm.continuousOn.continuousAt ((e i).open_target.mem_nhds hi)
  have around:∀ᶠ z in 𝓝 y,(e i).symm z∈(e j).source:=c.preimage_mem_nhds ((e j).open_source.mem_nhds hj)
  have ss:ContDiffAt ℝ ∞ (((A j).read)∘Q) y:=contMDiffAt_iff_contDiffAt.mp ((src j _ hj).2.comp y (tgt i _ hi))
  exact ⟨f,around.mono (fun z h=>(src j _ h).1.symm),ss.snd.fst⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_same_physical_ordinary_edge_has_its_native_centered_open_chart_as_chartAt_at_every_label
