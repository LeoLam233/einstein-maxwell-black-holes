import TOD4_GRAPH_APPENDIX_ACTUAL_COMPACT_JET_CONVERGENCE_R3
import TOD4_GRAPH_APPENDIX_ACTUAL_SCALAR_TRAJECTORY_R2

/-! Evaluating an original flux coefficient on the compact
physical jet range gives actual L² convergence on the same
chart. The measurable patch is zero outside the jet compact
set, and no external extension appears in the equation. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_compact_jet_coefficient_common_uniform_budget
    (Ω : Set SpaceModel) (hΩ : MeasurableSet Ω)
    (J : ℕ→SpaceModel→ActualGraphFullJet) (j : SpaceModel→ActualGraphFullJet)
    (K : Set ActualGraphFullJet) (hK : IsCompact K)
    (f : ActualGraphFullJet→ℝ) (c : ContinuousOn f K)
    (mJ : ∀ n,Measurable (J n)) (mj : Measurable j)
    (JR : ∀ n x,x∈Ω→J n x∈K) (jr : ∀ x∈Ω,j x∈K)
    (w : TendstoUniformlyOn J j atTop Ω) :
    ∃ C≥0,(∀ n x,x∈Ω→|(f∘J n) x|≤C) ∧
      (∀ x∈Ω,|(f∘j) x|≤C) ∧
      (∀ n,AEStronglyMeasurable (f∘J n) ((volume : Measure SpaceModel).restrict Ω)) ∧
      AEStronglyMeasurable (f∘j) ((volume : Measure SpaceModel).restrict Ω) ∧
      TendstoUniformlyOn (fun n=>f∘J n) (f∘j) atTop Ω := by
  classical
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn c
  let C := max 0 D
  have hC : 0≤C := le_max_left _ _
  have P (a : SpaceModel→ActualGraphFullJet) (ma : Measurable a) (r : ∀ x∈Ω,a x∈K) :
      (∀ x∈Ω,|(f∘a) x|≤C) ∧
      AEStronglyMeasurable (f∘a) ((volume : Measure SpaceModel).restrict Ω) := by
    let z := K.piecewise f (fun _=>(0:ℝ))
    have zM : Measurable z := c.measurable_piecewise continuous_const.continuousOn hK.measurableSet
    have ae : z∘a=ᵐ[(volume : Measure SpaceModel).restrict Ω] f∘a := by
      filter_upwards [ae_restrict_mem hΩ] with x hx
      exact piecewise_eq_of_mem K f (fun _=>(0:ℝ)) (r x hx)
    refine ⟨fun x hx=>?_,(zM.comp ma).aestronglyMeasurable.congr ae⟩
    have B := (hD _ (r x hx)).trans (le_max_right 0 D)
    simpa only [Function.comp_apply,Real.norm_eq_abs] using B
  exact ⟨C,hC,fun n=>(P (J n) (mJ n) (JR n)).1,(P j mj jr).1,
    fun n=>(P (J n) (mJ n) (JR n)).2,(P j mj jr).2,
    actualGraph_same_jet_coefficient_uniformOn J j f Ω K hK c w jr (Eventually.of_forall JR)⟩

theorem actualGraph_compact_jet_coefficient_native_L2
    (Ω : Set SpaceModel) (hΩ : MeasurableSet Ω) (hfin : (volume : Measure SpaceModel) Ω<⊤)
    (J : ℕ→SpaceModel→ActualGraphFullJet) (j : SpaceModel→ActualGraphFullJet)
    (K : Set ActualGraphFullJet) (hK : IsCompact K)
    (f : ActualGraphFullJet→ℝ) (c : ContinuousOn f K)
    (mJ : ∀ n,Measurable (J n)) (mj : Measurable j)
    (JR : ∀ n x,x∈Ω→J n x∈K) (jr : ∀ x∈Ω,j x∈K)
    (w : TendstoUniformlyOn J j atTop Ω) :
    ActualGraphScalarL2Trajectory ((volume : Measure SpaceModel).restrict Ω)
      (fun n=>f∘J n) (f∘j) := by
  obtain ⟨C,hC,JB,jB,m,B,V⟩ := actualGraph_compact_jet_coefficient_common_uniform_budget
    Ω hΩ J j K hK f c mJ mj JR jr w
  exact actualGraph_scalar_trajectory_of_uniformOn_finite Ω hΩ hfin _ _ m B C hC V JB jB

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_compact_jet_coefficient_common_uniform_budget
#print axioms EMClassification.Tod4.actualGraph_compact_jet_coefficient_native_L2
