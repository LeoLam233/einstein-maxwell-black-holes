import TOD4_S1_ACTUAL_COMPACT_MOVE_HAS_SAME_NATIVE_EXP_DISPLACEMENT_R3
import Mathlib.Topology.Homeomorph.Lemmas

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The actual compact spacetime piece can be sent to a finite
Euclidean product without forgetting any of its native points.
A nonzero chart weight recovers the original coordinate by
division of two actual observation slots. -/
def actualS1FiniteCutoffObservation {M I : Type*}
    (χ : I→M→ℝ) (chart : I→M→SpaceTimeModel) (p : M) :
    I→ℝ×SpaceTimeModel := fun i=>(χ i p,(χ i p) • chart i p)

theorem actualS1_finite_same_cutoff_observation_is_injective_on_original_compact_piece
    {M I : Type*} (K : Set M) (O : I→Set M)
    (χ : I→M→ℝ) (chart : I→M→SpaceTimeModel)
    (some : ∀ x∈K,∃ i,χ i x≠0)
    (inside : ∀ i x,χ i x≠0→x∈O i) (inj : ∀ i,InjOn (chart i) (O i)) :
    InjOn (actualS1FiniteCutoffObservation χ chart) K := by
  intro x X y _Y C
  obtain ⟨i,χ0⟩ := some x X
  have Q := congrFun C i
  have eq : χ i x=χ i y := congrArg Prod.fst Q
  have P : χ i x • chart i x=χ i x • chart i y := by
    have p : χ i x • chart i x=χ i y • chart i y := congrArg Prod.snd Q
    rwa [←eq] at p
  have H := congrArg (fun a : SpaceTimeModel=>(χ i x)⁻¹ • a) P
  simp only [smul_smul,inv_mul_cancel₀ χ0,one_smul] at H
  exact inj i (inside i x χ0) (inside i y (eq ▸ χ0)) H

theorem actualS1_finite_same_physical_observation_continuous_within_support_charts
    {M I : Type*} [TopologicalSpace M] (χ : I→M→ℝ)
    (chart : I→M→SpaceTimeModel) (O : I→Set M)
    (χC : ∀ i,Continuous (χ i)) (chartC : ∀ i,ContinuousOn (chart i) (O i))
    (Oo : ∀ i,IsOpen (O i)) (supp : ∀ i,tsupport (χ i)⊆O i) :
    Continuous (actualS1FiniteCutoffObservation χ chart) := by
  apply continuous_pi
  intro i
  refine (χC i).prodMk ?_
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases X : x∈O i
  · exact (χC i).continuousAt.smul ((chartC i x X).continuousAt ((Oo i).mem_nhds X))
  · have Z : x∉tsupport (χ i) := fun Y=>X (supp i Y)
    have E : (fun y=>χ i y • chart i y)=ᶠ[𝓝 x](fun _=>(0:SpaceTimeModel)) := by
      filter_upwards [(isClosed_tsupport (χ i)).isOpen_compl.eventually_mem Z] with y Y
      have e : χ i y=0 := notMem_support.mp (fun h=>Y (subset_tsupport _ h))
      rw [e,zero_smul]
    exact continuousAt_const.congr E.symm

theorem actualS1_same_finite_cutoff_chart_from_nonzero_observation_weight
    {M I : Type*} (χ : I→M→ℝ) (chart : I→M→SpaceTimeModel) (i : I) (p : M)
    (N : χ i p≠0) :
    let a := actualS1FiniteCutoffObservation χ chart p i
    a.1⁻¹ • a.2=chart i p := by
  change (χ i p)⁻¹ • ((χ i p) • chart i p)=chart i p
  rw [smul_smul,inv_mul_cancel₀ N,one_smul]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_finite_same_cutoff_observation_is_injective_on_original_compact_piece
#print axioms EMClassification.Tod4.actualS1_finite_same_physical_observation_continuous_within_support_charts
#print axioms EMClassification.Tod4.actualS1_same_finite_cutoff_chart_from_nonzero_observation_weight