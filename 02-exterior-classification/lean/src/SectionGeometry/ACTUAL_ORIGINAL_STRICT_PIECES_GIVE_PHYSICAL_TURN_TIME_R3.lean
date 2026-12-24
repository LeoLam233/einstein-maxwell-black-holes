import TOD4_S1_ACTUAL_ORIGINAL_CAUSAL_ARC_CANNOT_STAY_IN_STRICT_GRAPH_GERM_R2
import TOD4_S1_ACTUAL_ORIGINAL_GRAPH_CAUSAL_TAG_TURN_SINGLE_TIME

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- On the true rough graph, membership in both chronology opens is
excluded by the spacelike interior slice, and a whole omitted interval
by the spacelike corner stratum. The two labels need no finite-piece
hypothesis, even at accumulation points. -/
theorem ClassificationInput.actualS1_same_original_graph_has_one_physical_sheet_turn
    (H : ClassificationInput (M:=M) (S:=S)) {Γ P F : Set M} {b : ℝ→M} {l : ℝ}
    (A : ActualS1SameOriginalRoughCausalArc H Γ b l) (Po : IsOpen P) (Fo : IsOpen F)
    (interiorGraph : ∀ x∈Γ,x∈P→x∈F→ActualS1StrictConormalGerm H Γ x)
    (corner : ∀ x∈Γ,x∉P→x∉F→ActualS1StrictConormalGerm H (Γ\(P∪F)) x)
    (start : b 0∈P) (finish : b l∈F)
    (past : ∀ s∈Icc (0:ℝ) l,∀ t∈Icc (0:ℝ) l,s≤t→b t∈P→b s∈P)
    (future : ∀ s∈Icc (0:ℝ) l,∀ t∈Icc (0:ℝ) l,s≤t→b s∈F→b t∈F) :
    ∃ t∈Ioo (0:ℝ) l,b t∉P ∧ b t∉F ∧ MapsTo b (Ico 0 t) P ∧ MapsTo b (Ioc t l) F := by
  have T : Ioo (0:ℝ) l ⊆ (b ⁻¹' (P∩F))ᶜ := by
    intro t Tt X
    have TX := A.2.2.1 (Ioo_subset_Icc_self Tt)
    exact H.actualS1_native_rough_arc_cannot_stay_in_a_strict_original_graph_germ A Tt
      (interiorGraph _ TX X.1 X.2) ((show ∀ᶠ s in 𝓝 t,s∈Ioo (0:ℝ) l from isOpen_Ioo.mem_nhds Tt).mono (fun s S=>A.2.2.1 (Ioo_subset_Icc_self S)))
  have T' := closure_minimal T (((Po.inter Fo).preimage A.2.1).isClosed_compl)
  rw [closure_Ioo A.1.ne] at T'
  refine Tod4.actualS1_original_graph_causal_tags_force_one_common_turn_time
    (b ⁻¹' P) (b ⁻¹' F) (Po.preimage A.2.1) (Fo.preimage A.2.1) l A.1 start finish past future
    (fun t Tt P₀ F₀=>T' Tt ⟨P₀,F₀⟩) ?_
  intro a z a0 az zl
  by_contra bad
  have excl (s : ℝ) (S : s∈Ioo a z) : b s∉P∪F := fun h=>bad ⟨s,S,h⟩
  let m := (a+z)/2
  have mI : m∈Ioo a z := ⟨by dsimp only [m];linarith only [az],by dsimp only [m];linarith only [az]⟩
  have sub : Ioo a z⊆Ioo (0:ℝ) l := Ioo_subset_Ioo a0 zl
  have g (s : ℝ) (S : s∈Ioo a z) : b s∈Γ\(P∪F) := ⟨A.2.2.1 (Ioo_subset_Icc_self (sub S)),excl s S⟩
  have X := g m mI
  exact H.actualS1_native_rough_arc_cannot_stay_in_a_strict_original_graph_germ A (sub mI)
    (corner _ X.1 (fun h=>X.2 (Or.inl h)) (fun h=>X.2 (Or.inr h)))
    ((show ∀ᶠ s in 𝓝 m,s∈Ioo a z from isOpen_Ioo.mem_nhds mI).mono (fun s hs=>g s hs))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_original_graph_has_one_physical_sheet_turn
