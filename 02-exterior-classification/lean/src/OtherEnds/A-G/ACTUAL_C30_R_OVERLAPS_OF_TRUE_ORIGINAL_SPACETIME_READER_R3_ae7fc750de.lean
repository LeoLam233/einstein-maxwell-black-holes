import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_ORDINARY_FINITE_COMPONENT_USES_ITS_OWN_UNMODIFIED_TWO_REAL_ANGLE_COORDINATES_TO_ASSEMBLE_THE_NATIVE_SMOOTH_MANIFOLD_STRUCTURE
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

theorem ClassificationInput.every_true_ordinary_chart_overlap_of_the_same_actual_edge_is_smooth_through_its_own_native_spacetime_inverse_and_receiving_readout_so_the_component_owns_its_real_manifold_structure
    (H:ClassificationInput (M:=M) (S:=S)) {X:Type*}[TopologicalSpace X](q:X→M)
    (A:(i:X)→OriginalNormalizedSmoothNullLeafRoom H (q i))(e:X→OpenPartialHomeomorph X (ℝ×ℝ))
    (cent:∀x,x∈(e x).source)
    (src:∀i x,x∈(e i).source→((A i).read (q x)).2.1=e i x ∧ ContMDiffAt STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) ∞ (A i).read (q x))
    (tgt:∀i y,y∈(e i).target→ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel ∞ (q∘(e i).symm) y):
    ∃B:ChartedSpace (ℝ×ℝ) X,let _ : ChartedSpace (ℝ×ℝ) X:=B
      IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ X ∧ atlas (ℝ×ℝ) X=range e ∧
        ∀x:X,x∈(chartAt (ℝ×ℝ) x).source ∧ ∃i,chartAt (ℝ×ℝ) x=e i:=by
  apply the_native_unmodified_two_real_angle_readers_of_the_true_ordinary_finite_edge_component_give_a_manifold_structure_from_their_true_overlap_germs e (fun x=>⟨x,cent x⟩)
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
#print axioms EMClassification.ClassificationInput.every_true_ordinary_chart_overlap_of_the_same_actual_edge_is_smooth_through_its_own_native_spacetime_inverse_and_receiving_readout_so_the_component_owns_its_real_manifold_structure
