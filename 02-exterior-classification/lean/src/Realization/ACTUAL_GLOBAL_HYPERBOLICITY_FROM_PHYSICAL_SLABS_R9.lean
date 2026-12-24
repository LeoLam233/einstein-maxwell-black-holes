import TOD2_REALIZATION_ACTUAL_ORIGINAL_CAUSAL_CLOCK_WORD_PRODUCTION_R4
import TOD2_REALIZATION_ACTUAL_ABSOLUTE_CLOCK_CAUSAL_WORD_NORMALIZE_R9
import TOD2_REALIZATION_ACTUAL_COMPACT_CLOCKED_CAUSAL_WORD_LIMIT_R6
import TOD2_REALIZATION_ACTUAL_STRONG_CAUSALITY_FROM_PHYSICAL_CLOCK_SPEED
import Mathlib.Topology.Sequences

/-! Actual global hyperbolicity from bounded physical-clock slabs.
The closedness step produces a legal finite differentiable causal
word by local normal geodesics; it does not change the original
definition of a causal diamond. -/
namespace EMClassification
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M:Type*} [MetricSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel 1 M]
variable {g:MetricField M} {V:(x:M)→TVec x} {D:Set M} {T:D→ℝ} {K:ℝ}

omit [IsManifold STModel 1 M] in
theorem ActualNativeClockedCausalWord.actual_path_within_original_diamond
    {x y:D} (W:ActualNativeClockedCausalWord g V D T K x y) (t:Icc (T x) (T y)) :
    CausalIn g V D x (W.path t) ∧ CausalIn g V D (W.path t) y := by
  let a:Icc (T x) (T y):=⟨T x,le_rfl,W.order⟩
  let b:Icc (T x) (T y):=⟨T y,W.order,le_rfl⟩
  have F := W.confined a t t.property.1 D (fun k _=>(W.path k).property)
  have G := W.confined t b t.property.2 D (fun k _=>(W.path k).property)
  have e0 : W.path a=x := W.start
  have e1 : W.path b=y := W.stop
  rw [e0] at F
  rw [e1] at G
  exact ⟨F,G⟩

theorem actual_global_hyperbolicity_from_same_clock_and_compact_slabs
    (hg:SmoothTwoTensor g) (hL:LorentzSignature g)
    (hV:ContinuousDirection V) (time:∀x,g x (V x) (V x)<0)
    (Open:IsOpen D) (TC:Continuous T) (K0:0≤K)
    (Clock:ActualPhysicalClockGeometry g V D T K)
    (Slab:∀ p q:D,∃ C:Set D,IsCompact C ∧
      ∀ (r:D), CausalIn g V D p r → CausalIn g V D r q → (r ∈ C)) :
    GlobalHyperbolicityOn g V D := by
  have W := actual_same_physical_clock_geometry_builds_word g V D T K K0 Clock
  have P (x y:D) (J:CausalPieceIn g V D x y) : dist x y≤K*(T y-T x) := by
    obtain ⟨R⟩:=W x y (Relation.ReflTransGen.single J)
    have S := R.speed ⟨T x,le_rfl,R.order⟩ ⟨T y,R.order,le_rfl⟩ R.order
    rwa [R.start,R.stop] at S
  refine ⟨actual_strong_causality_from_same_physical_clock_speed g V D T TC K P,?_⟩
  intro x y
  let Δ:Set D:={q:D|CausalIn g V D x q ∧ CausalIn g V D q y}
  change IsCompact Δ
  obtain ⟨C,CC,HC⟩ := Slab x y
  have subset : Δ⊆C := fun t h=>HC t h.1 h.2
  apply CC.of_isClosed_subset _ subset
  apply isSeqClosed_iff_isClosed.mp
  intro q z H Q
  change ∀n,CausalIn g V D x (q n) ∧ CausalIn g V D (q n) y at H
  have left (n:ℕ) := W x (q n) (H n).1
  have right (n:ℕ) := W (q n) y (H n).2
  classical
  let a (n:ℕ) := Classical.choice (left n)
  let b (n:ℕ) := Classical.choice (right n)
  let A (n:ℕ) := (a n).normalizedPath
  let B (n:ℕ) := (b n).normalizedPath
  have Aa (n:ℕ) : A n ⟨0,le_rfl,zero_le_one⟩=x :=
    (a n).normalized_endpoints.1
  have Ab (n:ℕ) : A n ⟨1,zero_le_one,le_rfl⟩=q n :=
    (a n).normalized_endpoints.2
  have Ba (n:ℕ) : B n ⟨0,le_rfl,zero_le_one⟩=q n :=
    (b n).normalized_endpoints.1
  have Bb (n:ℕ) : B n ⟨1,zero_le_one,le_rfl⟩=y :=
    (b n).normalized_endpoints.2
  have AC (n:ℕ) (t:ActualClockUnitInterval) : A n t∈C := by
    have R := (a n).actual_path_within_original_diamond ((a n).normalizedClock t)
    exact HC _ R.1 (R.2.trans (H n).2)
  have BC (n:ℕ) (t:ActualClockUnitInterval) : B n t∈C := by
    have R := (b n).actual_path_within_original_diamond ((b n).normalizedClock t)
    exact HC _ ((H n).1.trans R.1) R.2
  let L:=K*(T y-T x)
  have L0 : 0≤L := mul_nonneg K0 (sub_nonneg.mpr ((a 0).order.trans (b 0).order))
  have LA (n:ℕ) (s t:ActualClockUnitInterval) : dist (A n s) (A n t)≤L*dist s t :=
    (((a n).normalized_clocked_causality_and_price).2 s t).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right (b n).order _) K0) (dist_nonneg))
  have LB (n:ℕ) (s t:ActualClockUnitInterval) : dist (B n s) (B n t)≤L*dist s t :=
    (((b n).normalized_clocked_causality_and_price).2 s t).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (a n).order _) K0) (dist_nonneg))
  have A0 : Tendsto (fun n=>A n ⟨0,le_rfl,zero_le_one⟩) atTop (𝓝 x) := by
    simp only [Aa];exact tendsto_const_nhds
  have A1 : Tendsto (fun n=>A n ⟨1,zero_le_one,le_rfl⟩) atTop (𝓝 z) := by
    simpa only [Ab] using Q
  have B0 : Tendsto (fun n=>B n ⟨0,le_rfl,zero_le_one⟩) atTop (𝓝 z) := by
    simpa only [Ba] using Q
  have B1 : Tendsto (fun n=>B n ⟨1,zero_le_one,le_rfl⟩) atTop (𝓝 y) := by
    simp only [Bb];exact tendsto_const_nhds
  exact ⟨actual_compact_clocked_causal_words_limit_endpoints g hg hL V hV time D Open C CC A AC
      (fun n=>(a n).normalized_clocked_causality_and_price.1) L L0 LA x z A0 A1,
    actual_compact_clocked_causal_words_limit_endpoints g hg hL V hV time D Open C CC B BC
      (fun n=>(b n).normalized_clocked_causality_and_price.1) L L0 LB z y B0 B1⟩

end
end EMClassification
#print axioms EMClassification.ActualNativeClockedCausalWord.actual_path_within_original_diamond
#print axioms EMClassification.actual_global_hyperbolicity_from_same_clock_and_compact_slabs
