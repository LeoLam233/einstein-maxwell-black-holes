import integration_tod3.SpinActualWeightedDiracDuality

/-! Weighted range-density criterion used by C30R. The ordinary
integral annihilator is generated from the actual Hilbert closed
range and not inserted as an assumption. Its only missing premise
in the final physical application is actual annihilator erasure. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

theorem actual_weighted_dirac_density_of_erasure
    (μ : Measure X) (ω : X→ℝ≥0) (hω : Measurable ω) (pω : ∀ x,0<ω x)
    (D : Submodule ℝ (SpinWeightedL2 E μ (fun x=>(ω x)⁻¹)))
    (erasure : ∀ ξ : X→E,MemLp ξ 2 (SpinWeightedMeasure μ ω)→
      (∀ t∈D,(∫ x,inner ℝ (ξ x) (t x) ∂μ)=0)→ξ =ᵐ[SpinWeightedMeasure μ ω] 0) :
    D.topologicalClosure=⊤ := by
  let W := D.topologicalClosure
  let _ : CompleteSpace W := D.isClosed_topologicalClosure.completeSpace_coe
  apply (Submodule.orthogonal_eq_bot_iff (K:=W)).mp
  change D.topologicalClosureᗮ=⊥
  rw [Submodule.orthogonal_closure]
  apply le_antisymm _ bot_le
  intro g hG
  by_cases e : g=0
  · rw [e]
    exact Submodule.zero_mem _
  · let ξ := spinWeightedDualRead μ ω g
    have P (t : SpinWeightedL2 E μ (fun x=>(ω x)⁻¹)) (ht : t∈D) :
        (∫ x,inner ℝ (ξ x) (t x) ∂μ)=0 :=
      (actual_spinWeightedDualRead_pair μ ω hω g t).symm.trans ((Submodule.mem_orthogonal' D g).mp hG t ht)
    exact False.elim (actual_spinWeightedDualRead_nonzero μ ω hω pω g e
      (erasure ξ (actual_spinWeightedDualRead_memLp μ ω hω pω g) P))

omit [CompleteSpace E] in
theorem actual_weighted_approximate_test
    {S : Type*} [AddCommGroup S] [Module ℝ S]
    (μ : Measure X) (ω : X→ℝ≥0)
    (D : S→ₗ[ℝ] SpinWeightedL2 E μ (fun x=>(ω x)⁻¹))
    (dense : D.range.topologicalClosure=⊤)
    (f : SpinWeightedL2 E μ (fun x=>(ω x)⁻¹)) (ε : ℝ) (hε : 0<ε) :
    ∃ η : S,‖f+D η‖<ε := by
  have h : -f∈closure (D.range : Set (SpinWeightedL2 E μ (fun x=>(ω x)⁻¹))) := by
    change -f∈D.range.topologicalClosure
    rw [dense]
    trivial
  obtain ⟨g,hg,hD⟩ := Metric.mem_closure_iff.mp h ε hε
  obtain ⟨η,rfl⟩ := hg
  refine ⟨η,?_⟩
  rw [dist_eq_norm,show -f-D η=-(f+D η) by abel,norm_neg] at hD
  exact hD

#print axioms actual_weighted_dirac_density_of_erasure
#print axioms actual_weighted_approximate_test
end
end EMClassification.Tod3.SpinWeak
