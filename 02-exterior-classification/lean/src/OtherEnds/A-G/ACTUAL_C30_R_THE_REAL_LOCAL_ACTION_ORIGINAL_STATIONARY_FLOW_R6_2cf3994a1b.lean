import TOD6_OTHER_END_ACTUAL_C30R_ORDINARY_CHART_AGREEMENT_OF_THE_ACTUAL_ORIGINAL_EVENT_LABELS_IS_PRESERVED_BY_VARYING_KILLING_TRANSLATIONS_AT_ANY_RECEIVING_CHART_WHERE_THE_TRUE_TRANSLATED_CENTER_LIES_R6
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

namespace OriginalNormalizedSmoothNullLeafRoom

def actualSelectedOrdinaryStep {H:ClassificationInput (M:=M) (S:=S)} {p:M}
    (A:OriginalNormalizedSmoothNullLeafRoom H p){X:Type*}[TopologicalSpace X]
    (q:X→M)(e:OpenPartialHomeomorph X (ℝ×ℝ))(w:ℝ×X):X:=
  e.symm ((A.read (H.flow.eval w.1 (q w.2))).2.1)

theorem using_the_original_physical_stationary_translate_and_the_same_selected_ordinary_edge_chart_gives_a_jointly_continuous_native_step_and_its_exact_receiving_angular_coordinate
    {H:ClassificationInput (M:=M) (S:=S)} {p:M}
    (A:OriginalNormalizedSmoothNullLeafRoom H p){X:Type*}[TopologicalSpace X](q:X→M)(qc:Continuous q)
    (e:OpenPartialHomeomorph X (ℝ×ℝ))(owned:∀x∈e.source,(A.read (q x)).2.1=e x)
    (x:X)(hx:x∈e.source)(readC:ContinuousAt A.read (q x)):
    let P:=A.actualSelectedOrdinaryStep q e
    P (0,x)=x ∧ ContinuousAt P (0,x) ∧
    ∀ᶠ w:ℝ×X in 𝓝 (0,x),P w∈e.source ∧ e (P w)=(A.read (H.flow.eval w.1 (q w.2))).2.1 ∧
      (A.read (q (P w))).2.1=(A.read (H.flow.eval w.1 (q w.2))).2.1:=by
  intro P
  let f:=fun w:ℝ×X=>H.flow.eval w.1 (q w.2)
  let k:=fun w:ℝ×X=>(A.read (f w)).2.1
  have f0:f (0,x)=q x:=H.flow.zero _
  have fc:Continuous f:=H.flow_smooth.continuous.comp (continuous_fst.prodMk (qc.comp continuous_snd))
  have g:ContinuousAt k (0,x):=((show ContinuousAt A.read (f (0,x)) from f0.symm ▸ readC).comp fc.continuousAt).snd.fst
  have kx:k (0,x)=e x:=by change (A.read (f (0,x))).2.1=e x;rw [f0,owned x hx]
  have kt:k (0,x)∈e.target:=kx.symm ▸ e.map_source hx
  have z:P (0,x)=x:=by change e.symm (k (0,x))=x;rw [kx,e.left_inv hx]
  have pc:ContinuousAt P (0,x):=(e.symm.continuousOn.continuousAt (e.open_target.mem_nhds kt)).comp g
  refine ⟨z,pc,?_⟩
  filter_upwards [g.preimage_mem_nhds (e.open_target.mem_nhds kt)] with w wt
  have src:P w∈e.source:=e.map_target wt
  have co:e (P w)=k w:=e.right_inv wt
  exact ⟨src,co,(owned _ src).trans co⟩
end OriginalNormalizedSmoothNullLeafRoom
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.using_the_original_physical_stationary_translate_and_the_same_selected_ordinary_edge_chart_gives_a_jointly_continuous_native_step_and_its_exact_receiving_angular_coordinate
