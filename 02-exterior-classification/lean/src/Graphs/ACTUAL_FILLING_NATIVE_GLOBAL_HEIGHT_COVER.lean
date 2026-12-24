import TOD4_GRAPH_ACTUAL_FILLING_GLOBAL_HEIGHT_L2_ABSORB_R2
import TOD4_GRAPH_ACTUAL_FILLING_PHYSICAL_KERNEL_LOCAL_CONSTANTS_R3

/-! The open balls selected on the actual compact filling have
strictly positive volume for the very same reference measure.
A finite subcover freezes the volume price before any smooth
load or height is varied. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric
open EMClassification.Tod3.SpinClifford
open scoped Topology BoundedContinuousFunction ENNReal
noncomputable section
variable {B : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [CompactSpace B]

theorem actualFilling_global_fixed_cover_absorbs_same_height
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (O : B→Opens B) (hO : ∀ x,x∈O x) :
    ∃ c>0,∀ (u : B→ᵇℝ) (F : ℝ),0≤F→
      Integrable (fun x=>(u x)^2) A.volume→
      (∀ p x,x∈O p→∀ y∈O p,|u x-u y|≤(‖u‖+F)/2) →
      ‖u‖≤F+2*Real.sqrt ((∫ x,(u x)^2 ∂A.volume)/c) := by
  classical
  let μ := A.volume
  let C := fun p : B=>(O p:Set B)
  obtain ⟨N,S⟩ := isCompact_univ.elim_finite_subcover C (fun p=>(O p).isOpen)
    (fun x _=>mem_iUnion.mpr ⟨x,hO x⟩)
  have Nn : N.Nonempty := by
    let x : B := Classical.choice (inferInstance : Nonempty B)
    obtain ⟨p,h⟩ := mem_iUnion.mp (S (mem_univ x))
    exact ⟨p,(mem_iUnion.mp h).1⟩
  let vol := fun p=>(μ (C p)).toReal
  have vp (p : B) : 0<vol p := ENNReal.toReal_pos
    (actualGraph_physical_atlas_open_positive A (C p) (O p).isOpen ⟨p,hO p⟩).ne'
    (measure_ne_top μ (C p))
  let c := N.inf' Nn vol
  have c₀ : 0<c := (Finset.lt_inf'_iff _).2 (fun p _=>vp p)
  refine ⟨c,c₀,?_⟩
  intro u F F₀ I osc
  apply actualFilling_absorb_global_height_using_same_L2 μ u I c F c₀ F₀
  intro x
  obtain ⟨p,h⟩ := mem_iUnion.mp (S (mem_univ x))
  obtain ⟨hp,hx⟩ := mem_iUnion.mp h
  exact ⟨C p,(O p).isOpen.measurableSet,Finset.inf'_le _ hp,fun y hy=>osc p x hx y hy⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_global_fixed_cover_absorbs_same_height