import TOD4_S1_ACTUAL_GROWING_LENGTH_WINDOWS_FROM_SAME_FINITE_ARCS_R3
import Mathlib.Topology.Compactness.Compact

open Set Filter Function Metric TopologicalSpace
open scoped Topology BoundedContinuousFunction
namespace EMClassification.Tod4
noncomputable section

/-- Diagonal compactness of instruments gives a true original
ambient curve, by the inverse of the one actual compact closed
embedding. Shrinking closed physical neighborhoods are retained
in that same curve. -/
theorem actualS1_common_compact_observations_give_same_original_ambient_half_line
    {M Y : Type*} [TopologicalSpace M] [MetricSpace Y]
    (K : Set M) (Kc : IsCompact K) (F : M→Y)
    (FE : Topology.IsClosedEmbedding (F∘Subtype.val : K→Y))
    (d : ℕ→ℝ) (D : ∀ n : ℕ,(n:ℝ)≤d n)
    (a : ∀ n,Icc (0:ℝ) (d n)→K) (C : NNReal)
    (L : ∀ n,LipschitzWith C ((F∘Subtype.val)∘a n))
    (U : ℕ→Set M) (Uc : ∀ j,IsClosed (U j))
    (inside : ∀ j,∀ᶠ n in atTop,∀ t,(a n t).val∈U j) :
    let ext := fun n t=>(a n (actualS1FiniteArcClockClamp (d n) (le_trans (Nat.cast_nonneg n) (D n)) t)).val
    ∃ b : ℝ→M,∃ φ : ℕ→ℕ,StrictMono φ ∧ Continuous b ∧
      (∀ t≥0,b t∈K∩⋂ j,U j) ∧ LipschitzOnWith C (F∘b) (Ici (0:ℝ)) ∧
      ∀ j : ℕ,∀ ε>0,∀ᶠ n in atTop,∀ s∈Icc (0:ℝ) (j:ℝ),
        dist (F (ext (φ n) s)) (F (b s))<ε := by
  classical
  intro ext
  let E : K→Y := F∘Subtype.val
  let X := range E
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp Kc
  have Ec : Continuous E := FE.isEmbedding.continuous
  have Xc : IsCompact X := isCompact_range Ec
  let Z := fun j=>E '' {x : K | x.val∈U j}
  have Zc (j : ℕ) : IsClosed (Z j) := by
    exact (((Uc j).preimage continuous_subtype_val).isCompact.image Ec).isClosed
  obtain ⟨v,φ,HM,V,mem,limits⟩ :=
    actualS1_finite_arcs_growing_length_give_one_physical_half_line X Xc d D
      (fun n=>E∘a n) C L (fun n t=>mem_range_self _)
      Z Zc (fun j=>(inside j).mono fun n N t=>⟨a n t,N t,rfl⟩)
  have Xmem (t : Ici (0:ℝ)) : v t∈X := (mem t).1
  let c : Ici (0:ℝ)→K := fun t=>Classical.choose (Xmem t)
  have P (t : Ici (0:ℝ)) : E (c t)=v t := Classical.choose_spec (Xmem t)
  have Cc : Continuous c := by
    apply FE.isEmbedding.isInducing.continuous_iff.mpr
    exact V.continuous.congr (fun t=>(P t).symm)
  let q : ℝ→Ici (0:ℝ) := fun t=>⟨max t 0,show 0≤max t 0 from le_max_right t 0⟩
  have Q : Continuous q := (continuous_id.max continuous_const).subtype_mk _
  let b : ℝ→M := fun t=>(c (q t)).val
  have A (t : ℝ) (T : 0≤t) : (q t).val=t := max_eq_left T
  have B (t : ℝ) : F (b t)=v (q t) := P (q t)
  refine ⟨b,φ,HM,continuous_subtype_val.comp (Cc.comp Q),fun t T=>⟨(c (q t)).property,?_⟩,?_,?_⟩
  · apply mem_iInter.mpr
    intro j
    obtain ⟨w,W,Ew⟩ := mem_iInter.mp (mem (q t)).2 j
    have ee : E w=E (c (q t)) := Ew.trans (P _).symm
    have E := FE.isEmbedding.injective ee
    change w.val∈U j at W
    rw [E] at W
    exact W
  · apply LipschitzOnWith.of_dist_le_mul
    intro s S t T
    change dist (F (b s)) (F (b t))≤_
    rw [B,B]
    have L := V.dist_le_mul (q s) (q t)
    change _≤(C:ℝ)*dist (q s).val (q t).val at L
    simpa only [A s S,A t T] using L
  · intro j ε e0
    obtain ⟨w,W,lim⟩ := limits j
    filter_upwards [lim ε e0] with n N s S
    have e : q s=(⟨s,S.1⟩ : Ici (0:ℝ)) := Subtype.ext (A s S.1)
    rw [B,e,←W ⟨s,S⟩]
    exact N ⟨s,S⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_common_compact_observations_give_same_original_ambient_half_line
