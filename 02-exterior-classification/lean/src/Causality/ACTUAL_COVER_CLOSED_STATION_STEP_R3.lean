import CAUSAL_ACTUAL_ARRIVAL_CLOSED_JOINTS_R2
import CAUSAL_ACTUAL_COVER_CONVEX_STATION_SHEET
import CAUSAL_ACTUAL_COVER_SHEET_INVERSE_REACH_R2

open Set Filter
open scoped Topology
namespace EMClassification

variable {M Y I : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace Y]

/-- A single limit step of the original finite word. Closedness of the
base relation produces a real confined piece chain, while the old
incoming lifted joints force all late old outgoing joints into this
same sheet. The result is reach plus actual outgoing lift convergence. -/
theorem actualCoverProjectedReach_closedStationStep
    (g : MetricField M) (V : (x : M) → TVec x)
    (D : Set M) (p : Y → D)
    (hc : IsClosed {w : D × D | CausalIn g V D w.1 w.2})
    (N : Set D) (hN : IsCausallyConvexIn g V D N)
    (W : I → Set Y) (hW : ∀ i, IsOpen (W i))
    (hdis : Pairwise fun i j => Disjoint (W i) (W j))
    (hcover : p ⁻¹' N ⊆ ⋃ i, W i)
    (i : I)
    (U : Set M) (hU : U = Subtype.val '' N)
    (q : U → Y) (hq : Continuous q)
    (hqright : ∀ x : U, (p (q x)).val = x.val)
    (hWmap : MapsTo p (W i) N)
    (hleft : ∀ (y : Y) (_hy : y ∈ W i),
      ∀ x : U, x.val = (p y).val → q x = y)
    {a : Y} (ha : a ∈ W i) (b : D) (hb : b ∈ N)
    {u v : ℕ → Y}
    (hu : Tendsto u atTop (𝓝 a))
    (hpu : Tendsto (p ∘ u) atTop (𝓝 (p a)))
    (hpv : Tendsto (p ∘ v) atTop (𝓝 b))
    (hold : ∀ᶠ n in atTop, p (u n) ∈ N ∧ p (v n) ∈ N ∧
      ActualCoverProjectedReach g V D p (u n) (v n)) :
    ∃ z : Y, p z = b ∧ ActualCoverProjectedReach g V D p a z ∧
      Tendsto v atTop (𝓝 z) := by
  classical
  subst U
  let aN : Subtype.val '' N := ⟨(p a).val,⟨p a,hWmap ha,rfl⟩⟩
  let bN : Subtype.val '' N := ⟨b.val,⟨b,hb,rfl⟩⟩
  have he : ∀ᶠ n in atTop, v n ∈ W i := by
    filter_upwards [hold,hu ((hW i).mem_nhds ha)] with n hn hi
    exact actualCoverProjectedReach_staysSheet g V D p N hN W hW hdis hcover
      hn.1 hn.2.1 hn.2.2 i hi
  have hrel : CausalIn g V D (p a) b := by
    apply hc.mem_of_tendsto (hpu.prodMk_nhds hpv)
    exact hold.mono fun n hn => actualCoverProjectedReach_forget g V D p hn.2.2
  have hlift : ActualCoverProjectedReach g V D p (q aN) (q bN) :=
    actualCoverProjectedReach_of_sheetInverse g V D (Subtype.val '' N) p q hq hqright
      (causalIn_confine_to_actualStation g V D N hN (hWmap ha) hb hrel)
  have hqa : q aN = a := hleft a ha aN rfl
  have hqb : p (q bN) = b := Subtype.ext (hqright bN)
  let vN (n : ℕ) : Subtype.val '' N :=
    if hn : p (v n) ∈ N then ⟨(p (v n)).val,⟨p (v n),hn,rfl⟩⟩ else bN
  have htN : Tendsto vN atTop (𝓝 bN) := by
    apply tendsto_subtype_rng.2
    have ht := continuous_subtype_val.continuousAt.tendsto.comp hpv
    apply ht.congr'
    filter_upwards [he] with n hn
    simp only [vN,dite_eq_left,hWmap hn,Function.comp_apply]
  have htq := hq.continuousAt.tendsto.comp htN
  have htv : Tendsto v atTop (𝓝 (q bN)) := by
    apply htq.congr'
    filter_upwards [he] with n hn
    apply hleft (v n) hn
    simp only [vN,dite_eq_left,hWmap hn]
  exact ⟨q bN,hqb,hqa ▸ hlift,htv⟩

end EMClassification

#print axioms EMClassification.actualCoverProjectedReach_closedStationStep
