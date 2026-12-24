import TOD6_OTHER_END_ACTUAL_SCREEN_ARRIVAL_KEEPS_PATCH
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)} {o : H.outside}

/-- Transport data through a prompt half-ray. Every rescaling is
the actual affine speed change from no-corner on the same causal
chain, and is positive. Q can retain a concrete visited patch. -/
theorem other_end_actual_prompt_real_half_chain_transports_screen_data
    (Q : actualPathClassCover o → SpaceTimeModel → Prop)
    (hScale : ∀ {v K : SpaceTimeModel} {q : actualPathClassCover o}, Q q v →
      ∀ s : ℝ, 0 < s → K = s • v → Q q K)
    (hPass : ∀ {p q : actualPathClassCover o} (L : H.NormalLeg o p q),
      L.world = 0 → Q p L.k0 → Q q L.k1)
    {a r b x : actualPathClassCover o} (L₀ : H.NormalLeg o a r) (hL₀ : L₀.world = 0)
    (h0 : Q r L₀.k1) (hNo : ¬ H.coverStrict o a b) (chain : H.nullChain o r x) :
    ∀ {y} (K : H.NormalLeg o x y), K.world = 0 → H.coverReach o y b → Q x K.k0 := by
  have noShort {u v : actualPathClassCover o} (hU : H.coverReach o a u)
      (hV : H.coverReach o v b) : ¬ H.coverStrict o u v := by
    intro h
    exact hNo ((H.actualCover_pushup o hV).1 _ ((H.actualCover_pushup o hU).2 _ h))
  induction chain with
  | refl =>
    intro y K hn hTail
    obtain ⟨s,hs,he⟩ := L₀.no_corner K hL₀ hn (noShort Relation.ReflTransGen.refl hTail)
    exact hScale h0 s hs he
  | @tail u v hPre hEdge ih =>
    intro y K hn hTail
    obtain ⟨L,hL⟩ := hEdge
    have hArrival := ih L hL (Relation.ReflTransGen.trans K.link hTail)
    have hp := Relation.ReflTransGen.trans L₀.link (ActualFirstConnector.null_prefix hPre)
    obtain ⟨s,hs,he⟩ := L.no_corner K hL hn (noShort hp hTail)
    exact hScale (hPass L hL hArrival) s hs he

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_prompt_real_half_chain_transports_screen_data