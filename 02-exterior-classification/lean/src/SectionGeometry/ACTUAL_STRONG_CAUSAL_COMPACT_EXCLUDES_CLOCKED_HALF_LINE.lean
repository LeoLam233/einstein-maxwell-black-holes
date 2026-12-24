import INPUT_FOUNDATION
import Mathlib.Topology.Compactness.Compact

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- In the original open domain, a compactly imprisoned causal half-line
cannot keep paying the physical lower speed of the same local clocks.
An accumulation event is revisited cofinally; causal convexity traps the
entire translated tail in a single bounded clock room. -/
theorem actualS1_strong_causal_native_compact_forbids_clocked_half_line
    (g : MetricField M) (V : (x : M)→TVec x)
    (D : Set M) (strong : StronglyCausalOn g V D)
    (K : Set D) (Kc : IsCompact K) (b : ℝ→D)
    (inK : ∀ t≥0,b t∈K)
    (ord : ∀ s t,0≤s→s≤t→CausalIn g V D (b s) (b t))
    (rooms : ∀ x∈K,∃ U : Set D,IsOpen U ∧ x∈U ∧
      ∃ τ : D→ℝ,∃ B : ℝ,∃ c>0,
        (∀ y∈U,|τ y|≤B) ∧
        ∀ s t,0≤s→s≤t→MapsTo b (Icc s t) U→c*(t-s)≤τ (b t)-τ (b s)) : False := by
  have kb : ∀ᶠ t in atTop,b t∈K :=
    (eventually_ge_atTop (0:ℝ)).mono inK
  obtain ⟨x,X,H⟩ := Kc.exists_mapClusterPt_of_frequently kb.frequently
  obtain ⟨U,Uo,xU,τ,B,c,c0,cap,rate⟩ := rooms x X
  obtain ⟨N,No,xN,NU,Nconv⟩ := strong x U Uo xU
  have J := mapClusterPt_iff_frequently.mp H N (No.mem_nhds xN)
  obtain ⟨s,S,s0⟩ := (J.and_eventually (eventually_ge_atTop (0:ℝ))).exists
  have B0 : 0≤B := (abs_nonneg _).trans (cap (b s) (NU S))
  let L := s+(2*B+1)/c
  have Ls : s≤L := le_add_of_nonneg_right (div_nonneg (by linarith only [B0]) c0.le)
  obtain ⟨t,T,Lt⟩ := (J.and_eventually (eventually_ge_atTop L)).exists
  have st : s≤t := Ls.trans Lt
  have W : MapsTo b (Icc s t) U := by
    intro r R
    exact NU (Nconv (b s) S (b t) T (b r) (ord s r s0 R.1) (ord r t (s0.trans R.1) R.2))
  have h := rate s t s0 st W
  have p := abs_le.mp (cap (b s) (NU S))
  have q := abs_le.mp (cap (b t) (NU T))
  have low : 2*B+1≤c*(t-s) := by
    have E : (2*B+1)/c≤t-s := by dsimp only [L] at Lt; linarith only [Lt]
    simpa only [mul_comm c] using (div_le_iff₀ c0).mp E
  linarith only [low,h,p.1,q.2]

end
end EMClassification
#print axioms EMClassification.actualS1_strong_causal_native_compact_forbids_clocked_half_line
