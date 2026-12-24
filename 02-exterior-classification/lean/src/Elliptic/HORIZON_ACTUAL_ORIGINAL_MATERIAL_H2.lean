import TOD4_HORIZON_ACTUAL_SAME_ORIGINAL_GRAPH_C1_H2
import TOD4_GRAPH_APPENDIX_ACTUAL_MATERIAL_C1_H2_READ

/-! Genuine local H² and C¹ prices on the physical event-horizon
graph, before introducing or unfolding any coefficient matrices. -/
namespace EMClassification
open Set Filter Function MeasureTheory Metric TopologicalSpace Tod4
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators Manifold ContDiff ENNReal
noncomputable section

structure ActualHorizonMaterialH2Data
    (b : SpaceModel→ℝ) (r : ℝ) (W : Ix3→Ix3→SpaceModel→ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 b (ball 0 r)
  memLpB : MemLp b 2 ((volume : Measure SpaceModel).restrict (ball 0 r))
  memLpD : ∀ j,MemLp (fun x=>fderiv ℝ b x (endUnitAxis j)) 2
    ((volume : Measure SpaceModel).restrict (ball 0 r))
  memLpDD : ∀ i j,MemLp (W i j) 2 ((volume : Measure SpaceModel).restrict (ball 0 r))
  weakD : ∀ j,TestedWeakDerivative volume ⟨ball 0 r,isOpen_ball⟩ (endUnitAxis j) b
    (fun x=>fderiv ℝ b x (endUnitAxis j))
  weakDD : ∀ i j,TestedWeakDerivative volume ⟨ball 0 r,isOpen_ball⟩ (endUnitAxis i)
    (fun x=>fderiv ℝ b x (endUnitAxis j)) (W i j)

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology

namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

theorem actual_box_material_H2_data (D : H.ActualHorizonGraphBox p V)
    (hZero : ∀ φ : M→ℝ,ContMDiff STModel 𝓘(ℝ) ∞ φ→HasCompactSupport φ→tsupport φ⊆V→
      H.actualNullAreaDistribution (chronoPast H.g H.timeDirection H.saturatedEnd) φ=0) :
    ∃ r>0,∃ W : Ix3→Ix3→SpaceModel→ℝ,ActualHorizonMaterialH2Data D.b r W := by
  obtain ⟨d,hd,⟨α,B,hα,_,_,V₀,DV₀,HV₀⟩,Q⟩ := D.actual_box_same_original_graph_C1Holder_and_H2 hZero
  obtain ⟨_,_,W,_,HW⟩ := Q
  have T := actualGraph_material_ball_C1_and_H2_slots 0 d hd D.b D.C D.lip α B hα V₀ DV₀ HV₀ W HW
  exact ⟨d/8,by positivity,fun i j x=>W i j x,T.1,T.2.1,T.2.2.1,T.2.2.2.1,T.2.2.2.2.1,T.2.2.2.2.2⟩

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.actual_box_material_H2_data
