import TOD4_S1_ACTUAL_TRUE_BAND_SIDE_GLUE_R2

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- The original relative DOC frontier of the retained band
can only be its physical transverse rim or its time annulus.
Heights and projection are needed continuously only on the
larger genuine room containing the closed band. -/
theorem actualS1_true_relative_band_frontier_has_only_its_transverse_rim_or_same_clock_edge
    {D Q : Type*} [TopologicalSpace D] [TopologicalSpace Q]
    (R : Set D) (Ro : IsOpen R) (b : D→Q) (bC : ContinuousOn b R)
    (d : D→ℝ) (dC : ContinuousOn d R)
    (V : Set Q) (Vo : IsOpen V) (ρ : ℝ) :
    let W : Set D := R∩b⁻¹' V∩{x| |d x|<ρ}
    closure W⊆R →
      IsOpen W ∧ ∀ x∈frontier W,b x∈closure V ∧ |d x|≤ρ ∧
        (b x∈frontier V∨ |d x|=ρ) := by
  intro W WR
  have O : IsOpen (R∩b⁻¹' V) := bC.isOpen_inter_preimage Ro Vo
  have C : IsOpen (R∩{x | |d x|<ρ}) := (continuous_abs.comp_continuousOn dC).isOpen_inter_preimage Ro isOpen_Iio
  have Wo : IsOpen W := by
    have H : W=(R∩b⁻¹' V)∩(R∩{x| |d x|<ρ}) := by
      ext x
      exact ⟨fun X=>⟨X.1,⟨X.1.1,X.2⟩⟩,fun X=>⟨X.1,X.2.2⟩⟩
    exact H.symm ▸ O.inter C
  refine ⟨Wo,?_⟩
  intro x X
  have cX : x∈closure W := frontier_subset_closure X
  have inR : x∈R := WR cX
  have bc : ContinuousAt b x := (bC x inR).continuousAt (Ro.mem_nhds inR)
  have dc : ContinuousAt d x := (dC x inR).continuousAt (Ro.mem_nhds inR)
  have B : b x∈closure V := by
    apply mem_closure_iff_nhds.mpr
    intro U Un
    obtain ⟨y,hY,yW⟩ := mem_closure_iff_nhds.mp cX (b ⁻¹' U) (bc.tendsto Un)
    exact ⟨b y,hY,yW.1.2⟩
  have L : |d x|≤ρ := by
    by_contra H
    have N : {y | ρ < |d y|}∈𝓝 x := (continuous_abs.continuousAt.comp dc).tendsto (Ioi_mem_nhds (lt_of_not_ge H))
    obtain ⟨y,Y,yW⟩ := mem_closure_iff_nhds.mp cX _ N
    have A : ρ < |d y| := Y
    have B : |d y|<ρ := yW.2
    exact lt_asymm A B
  refine ⟨B,L,?_⟩
  rcases eq_or_lt_of_le L with H|H
  · exact Or.inr H
  · apply Or.inl
    rw [frontier,Vo.interior_eq]
    have F : x∉W := by
      rw [frontier,Wo.interior_eq] at X
      exact X.2
    exact ⟨B,fun N=>F ⟨⟨inR,N⟩,H⟩⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_relative_band_frontier_has_only_its_transverse_rim_or_same_clock_edge

