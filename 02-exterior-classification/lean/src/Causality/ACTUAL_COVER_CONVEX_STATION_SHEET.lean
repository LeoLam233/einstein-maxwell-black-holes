import CAUSAL_ACTUAL_COVER_PROJECTED_REACH
import CAUSAL_ACTUAL_SAME_COVER_SEGMENT_LIFT
import DOC_ACTUAL_CAUSAL_VISIT_INTERVAL

open Set
namespace EMClassification

variable {M Y I : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace Y]

/-- An edge in the compressed word can contain many original pieces.
Convexity confines all of them, not just their joints, and no piece can
switch sheets even though its own parametrization is left unchanged. -/
theorem actualCoverProjectedReach_staysSheet
    (g : MetricField M) (V : (x : M) → TVec x)
    (D : Set M) (p : Y → D) (N : Set D) (hN : IsCausallyConvexIn g V D N)
    (W : I → Set Y) (hW : ∀ i, IsOpen (W i))
    (hdis : Pairwise fun i j => Disjoint (W i) (W j))
    (hcover : p ⁻¹' N ⊆ ⋃ i, W i)
    {a b : Y} (ha : p a ∈ N) (hb : p b ∈ N)
    (h : ActualCoverProjectedReach g V D p a b)
    (i : I) (hai : a ∈ W i) : b ∈ W i := by
  change Relation.ReflTransGen (ActualCoverProjectedPiece g V D p) a b at h
  induction h with
  | refl => exact hai
  | @tail b z hab hbz ih =>
    have hbN : p b ∈ N := hN (p a) ha (p z) hb (p b)
      (actualCoverProjectedReach_forget g V D p hab)
      (Relation.ReflTransGen.single (actualCoverProjectedPiece_forget g V D p hbz))
    obtain ⟨c,d,hd0,hd1,hd,hcd,hc,hv⟩ := hbz
    have hm : MapsTo c (Icc (0 : ℝ) 1) D := by
      intro t ht
      rw [hcd ht]
      exact (p (d t)).property
    have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
    have hproj (t : ℝ) (ht : t ∈ Icc 0 1) :
        (⟨c t,hm ht⟩ : D) = p (d t) := Subtype.ext (hcd ht)
    have h0N : (⟨c 0,hm h0⟩ : D) ∈ N := by rw [hproj 0 h0,hd0]; exact hbN
    have h1N : (⟨c 1,hm h1⟩ : D) ∈ N := by rw [hproj 1 h1,hd1]; exact hb
    have hcov : MapsTo d (Icc (0 : ℝ) 1) (⋃ i, W i) := by
      intro t ht
      apply hcover
      change p (d t) ∈ N
      rw [← hproj t ht]
      exact actualRelativeCausalPiece_visit_between g V D c hm hc hv N hN h0 h1 ht h0N h1N
    have hi0 : d 0 ∈ W i := by rw [hd0]; exact ih hbN
    have hi1 := actualCoverSegment_staysSheet (Icc (0 : ℝ) 1)
      (convex_Icc (0 : ℝ) 1).isPreconnected d hd W hW hdis hcov h0 i hi0 h1
    rw [hd1] at hi1
    exact hi1

end EMClassification

#print axioms EMClassification.actualCoverProjectedReach_staysSheet
