import TOD2_REALIZATION_ACTUAL_SAME_COLLAR_TENSOR_AND_VECTOR_GLUE_R2
import CAUSAL
import TOD2_REALIZATION_ORIGINAL_OPEN_COLLAR_GLUING_TOPOLOGY_R6

/-! The genuine native metric and Faraday form are bundled in the
same actual tangent fibers after attaching physical open collars.
This upgrades the raw bilinear equality to the very MetricField
type used by the published input and its causal relations. -/
namespace EMClassification.ConverseGlue
open Set Function Topology
open scoped Manifold
noncomputable section
set_option autoImplicit false

def originalTransportCLMTwo {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B:E→L[ℝ]E→L[ℝ]ℝ) (A:E→L[ℝ]E) : E→L[ℝ]E→L[ℝ]ℝ :=
  ((ContinuousLinearMap.compL ℝ E E ℝ).flip A).comp (B.comp A)

variable {X I:Type*} {C:I→Type*} [TopologicalSpace X] [∀i,TopologicalSpace (C i)]

def originalGluedMetricField (e:∀i,OpenPartialHomeomorph (C i) X)
    [ChartedSpace SpaceTimeModel (Space e)]
    (Jx:X→SpaceTimeModel≃L[ℝ]SpaceTimeModel) (Jc:∀i,C i→SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (B:X→SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ)
    (Q:∀i,C i→SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ) : MetricField (Space e)
  | Sum.inl x=>originalTransportCLMTwo (B x) (Jx x).symm.toContinuousLinearMap
  | Sum.inr ⟨i,⟨c,_⟩⟩=>originalTransportCLMTwo (Q i c) (Jc i c).symm.toContinuousLinearMap

theorem original_glued_bundled_metricField_exact_physical_component
    (e:∀i,OpenPartialHomeomorph (C i) X)
    [ChartedSpace SpaceTimeModel (Space e)]
    (Jx:X→SpaceTimeModel≃L[ℝ]SpaceTimeModel) (Jc:∀i,C i→SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (D:∀i,C i→SpaceTimeModel→L[ℝ]SpaceTimeModel)
    (B:X→SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ)
    (Q:∀i,C i→SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ)
    (comp:∀i c,c∈(e i).source→∀u,Jc i c u=Jx (e i c) (D i c u))
    (overlap:∀i c,c∈(e i).source→∀u v,B (e i c) (D i c u) (D i c v)=Q i c u v) :
    let G:=originalGluedMetricField e Jx Jc B Q
    (∀x u v,G (exteriorIncl e x) (Jx x u) (Jx x v)=B x u v) ∧
    (∀i c u v,G (collarIncl e i c) (Jc i c u) (Jc i c v)=Q i c u v) := by
  have eq (p:Space e) (u v:SpaceTimeModel) :
      originalGluedMetricField e Jx Jc B Q p u v=
      originalGluedCovariantTwo e Jx Jc (fun x u v=>B x u v) (fun i c u v=>Q i c u v) p u v := by
    rcases p with x|⟨i,c⟩ <;> rfl
  have E := original_glued_covariant_two_reads_exactly_both_physical_pieces e Jx Jc D
    (fun x u v=>B x u v) (fun i c u v=>Q i c u v) comp overlap
  exact ⟨fun x u v=>(eq _ _ _).trans (E.1 x u v),fun i c u v=>(eq _ _ _).trans (E.2 i c u v)⟩

theorem original_glued_bundled_same_metric_is_lorentz
    (e:∀i,OpenPartialHomeomorph (C i) X)
    [ChartedSpace SpaceTimeModel (Space e)]
    (Jx:X→SpaceTimeModel≃L[ℝ]SpaceTimeModel) (Jc:∀i,C i→SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (B:X→SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ)
    (Q:∀i,C i→SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ)
    (Bx:∀x,∃A:SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀u v,B x u v=
      -(A u 0*A v 0)+∑i:Fin 3,A u i.succ*A v i.succ)
    (Qc:∀i c,∃A:SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀u v,Q i c u v=
      -(A u 0*A v 0)+∑j:Fin 3,A u j.succ*A v j.succ) :
    LorentzSignature (originalGluedMetricField e Jx Jc B Q) := by
  intro p
  rcases p with x|⟨i,⟨c,h⟩⟩
  · obtain ⟨A,H⟩:=Bx x
    refine ⟨(Jx x).symm.trans A,fun u v=>?_⟩
    exact H ((Jx x).symm u) ((Jx x).symm v)
  · obtain ⟨A,H⟩:=Qc i c
    refine ⟨(Jc i c).symm.trans A,fun u v=>?_⟩
    exact H ((Jc i c).symm u) ((Jc i c).symm v)

theorem original_glued_bundled_same_Faraday_is_alternating
    (e:∀i,OpenPartialHomeomorph (C i) X)
    [ChartedSpace SpaceTimeModel (Space e)]
    (Jx:X→SpaceTimeModel≃L[ℝ]SpaceTimeModel) (Jc:∀i,C i→SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (B:X→SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ)
    (Q:∀i,C i→SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ)
    (Bx:∀x u,B x u u=0) (Qc:∀i c u,Q i c u u=0) :
    ∀p u, originalGluedMetricField e Jx Jc B Q p u u=0 := by
  rintro (x|⟨i,⟨c,h⟩⟩) u
  · exact Bx x ((Jx x).symm u)
  · exact Qc i c ((Jc i c).symm u)

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_glued_bundled_metricField_exact_physical_component
#print axioms EMClassification.ConverseGlue.original_glued_bundled_same_metric_is_lorentz
#print axioms EMClassification.ConverseGlue.original_glued_bundled_same_Faraday_is_alternating
