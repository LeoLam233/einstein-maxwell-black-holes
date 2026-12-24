import DOC_ACTUAL_CAUSAL_VISIT_INTERVAL
import Mathlib.Topology.Sequences

open Set Filter
open scoped Topology

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- Each actual witness piece between endpoints of a causally convex
station stays within that station, including its closed ends. -/
theorem causalPieceIn_confine_to_actualStation
    (g : MetricField M) (V : (x : M) → TVec x) (D : Set M)
    (N : Set D) (hN : IsCausallyConvexIn g V D N)
    {x y : D} (hx : x ∈ N) (hy : y ∈ N) (h : CausalPieceIn g V D x y) :
    CausalPieceIn g V (Subtype.val '' N) ⟨x.val,⟨x,hx,rfl⟩⟩ ⟨y.val,⟨y,hy,rfl⟩⟩ := by
  obtain ⟨c,h0,h1,hm,hc,hv⟩ := h
  have hc0 : (⟨c 0,hm ⟨le_rfl,zero_le_one⟩⟩ : D) = x := Subtype.ext h0
  have hc1 : (⟨c 1,hm ⟨zero_le_one,le_rfl⟩⟩ : D) = y := Subtype.ext h1
  refine ⟨c,h0,h1,?_,hc,hv⟩
  intro t ht
  have hNt := actualRelativeCausalPiece_visit_between g V D c hm hc hv N hN
    (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩) ht
    (hc0.symm ▸ hx) (hc1.symm ▸ hy)
  exact ⟨⟨c t,hm ht⟩,hNt,rfl⟩

/-- Restrict an actual finite-piece causal connection to a truly
causally convex station. This is the form lifted by a single inverse sheet. -/
theorem causalIn_confine_to_actualStation
    (g : MetricField M) (V : (x : M) → TVec x) (D : Set M)
    (N : Set D) (hN : IsCausallyConvexIn g V D N)
    {x y : D} (hx : x ∈ N) (hy : y ∈ N) (h : CausalIn g V D x y) :
    CausalIn g V (Subtype.val '' N) ⟨x.val,⟨x,hx,rfl⟩⟩ ⟨y.val,⟨y,hy,rfl⟩⟩ := by
  change Relation.ReflTransGen (CausalPieceIn g V D) x y at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail p q hpq hpq' ih =>
    have hpN : p ∈ N := hN x hx q hy p hpq (Relation.ReflTransGen.single hpq')
    exact (ih hpN).tail (causalPieceIn_confine_to_actualStation g V D N hN hpN hy hpq')

end EMClassification

namespace EMClassification

/-- Extract the fixed original source/target labels and every projected
joint on one subsequence. Compactness is used only for these sets,
never for the complete covering preimage of the base diamond. -/
theorem actualArrivalLabels_joints_subseq
    {X Y I : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [FirstCountableTopology Y] [Finite I]
    (D : Set X) (hD : IsCompact D) (A B : Set Y) (hA : IsCompact A) (hB : IsCompact B)
    (q : ℕ → I → D) (u : ℕ → A) (v : ℕ → B) :
    ∃ qLim : I → D, ∃ uLim : A, ∃ vLim : B, ∃ σ : ℕ → ℕ,
      StrictMono σ ∧
      (∀ i, Tendsto (fun n => (q (σ n) i).val) atTop (𝓝 (qLim i).val)) ∧
      Tendsto (fun n => (u (σ n)).val) atTop (𝓝 uLim.val) ∧
      Tendsto (fun n => (v (σ n)).val) atTop (𝓝 vLim.val) := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let Q (n : ℕ) : (I → D) × A × B := (q n,u n,v n)
  obtain ⟨⟨qLim,uLim,vLim⟩,σ,hm,ht⟩ := CompactSpace.tendsto_subseq Q
  have hq : Tendsto (fun n => q (σ n)) atTop (𝓝 qLim) := continuous_fst.continuousAt.tendsto.comp ht
  have hu : Tendsto (fun n => u (σ n)) atTop (𝓝 uLim) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp ht
  have hv : Tendsto (fun n => v (σ n)) atTop (𝓝 vLim) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp ht
  refine ⟨qLim,uLim,vLim,σ,hm,?_,continuous_subtype_val.continuousAt.tendsto.comp hu,
    continuous_subtype_val.continuousAt.tendsto.comp hv⟩
  intro i
  exact continuous_subtype_val.continuousAt.tendsto.comp ((continuous_apply i).continuousAt.tendsto.comp hq)

end EMClassification

#print axioms EMClassification.causalPieceIn_confine_to_actualStation
#print axioms EMClassification.causalIn_confine_to_actualStation
#print axioms EMClassification.actualArrivalLabels_joints_subseq
