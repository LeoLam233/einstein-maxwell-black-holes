import TOD6_HORIZON_GENERATOR_ACTUAL_TRANSPORT_TRUE_ALL_CHARTS_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_TRANSPORT_UNIQUE_BACK_R4

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open ClassificationInput

theorem generator_transport_out_in (p : M) {z : (M × SpaceTimeModel) × SpaceTimeModel}
    (hz : z.1.1 ∈ (extChartAt STModel p).source) :
    generatorTransportOut p (generatorTransportIn p z) = z := by
  apply Prod.ext
  · exact phaseOut_in p hz
  · have h := phaseOut_in p (z := (z.1.1,z.2)) hz
    exact congrArg (fun a : M × SpaceTimeModel => a.2) h

namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}
    {c d : ℝ → (M × SpaceTimeModel) × SpaceTimeModel} {t a b : ℝ}

theorem generator_transport_read (hc : ∀ t ∈ Icc a b, H.GeneratorTransportAt c t)
    (hp : ∀ t ∈ Icc a b, (c t).1.1 ∈ (extChartAt STModel p).source) :
    ∀ t ∈ Icc a b, ((generatorTransportIn p ∘ c) t).1.1 ∈ (extChartAt STModel p).target ∧
      HasDerivAt (generatorTransportIn p ∘ c)
        (generatorTransportVector (coordTensor H.g p) ((generatorTransportIn p ∘ c) t)) t :=
  fun t ht => ⟨(extChartAt STModel p).map_source (hp t ht),(hc t ht).written p (hp t ht)⟩

theorem transport_local_iff (hab : a ≤ b) (hc : ∀ t ∈ Icc a b, H.GeneratorTransportAt c t)
    (hd : ∀ t ∈ Icc a b, H.GeneratorTransportAt d t)
    (hp : ∀ t ∈ Icc a b, (c t).1.1 ∈ (extChartAt STModel p).source ∧
      (d t).1.1 ∈ (extChartAt STModel p).source) :
    c a = d a ↔ c b = d b := by
  have h₁ := generator_transport_read (p:=p) hc fun t ht => (hp t ht).1
  have h₂ := generator_transport_read (p:=p) hd fun t ht => (hp t ht).2
  have hg := generator_transport_vector_smooth H.g H.g_smooth H.lorentz p
  have hg' (q : GeneratorTransportState) (hq : q.1.1 ∈ (extChartAt STModel p).target) :
      ContDiffAt ℝ 1 (generatorTransportVector (coordTensor H.g p)) q :=
    ((hg q hq).contDiffAt (((isOpen_extChartAt_target p).preimage continuous_fst.fst).mem_nhds hq)).of_le (by simp)
  have h3 (t) (ht : t ∈ Icc a b) (he : (generatorTransportIn p ∘ c) t = (generatorTransportIn p ∘ d) t) : c t = d t :=
    (generator_transport_out_in p (z:=c t) (hp t ht).1).symm.trans
      ((congrArg (generatorTransportOut p) he).trans (generator_transport_out_in p (z:=d t) (hp t ht).2))
  constructor
  · intro ha
    exact h3 b (right_mem_Icc.mpr hab) (generator_transport_arc_unique (coordTensor H.g p) _ hg' h₁ h₂
      (congrArg (generatorTransportIn p) ha) (right_mem_Icc.mpr hab))
  intro hb
  exact h3 a (left_mem_Icc.mpr hab) (generator_transport_arc_unique_back (coordTensor H.g p) _ hg' h₁ h₂
    (congrArg (generatorTransportIn p) hb) (left_mem_Icc.mpr hab))

theorem transport_uniq_near (hc : ∀ t ∈ Icc a b, H.GeneratorTransportAt c t)
    (hd : ∀ t ∈ Icc a b, H.GeneratorTransportAt d t) (ht : t ∈ Icc a b) :
    ∀ᶠ s in 𝓝[Icc a b] t, c t = d t ↔ c s = d s := by
  let _ : T2Space M := H.hausdorff
  have h₁ := (hc t ht).geo.cont
  have h₂ := (hd t ht).geo.cont
  by_cases he : (c t).1.1 = (d t).1.1
  · let p := (c t).1.1
    let A := (extChartAt STModel p).source
    have ho : IsOpen A := isOpen_extChartAt_source p
    have hp : (c t).1.1 ∈ A := mem_extChartAt_source p
    have hq : (d t).1.1 ∈ A := he ▸ hp
    have hx : ∀ᶠ r in 𝓝 t, (c r).1.1 ∈ A ∧ (d r).1.1 ∈ A :=
      (h₁.eventually (ho.eventually_mem hp)).and (h₂.eventually (ho.eventually_mem hq))
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hx
    rw [Real.ball_eq_Ioo] at hsub
    have ht' : t ∈ Ioo (t-ε) (t+ε) := ⟨by linarith,by linarith⟩
    have loc {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
        (hu' : u ∈ Ioo (t-ε) (t+ε)) (hv' : v ∈ Ioo (t-ε) (t+ε)) (huv : u ≤ v) :
        c u = d u ↔ c v = d v :=
      transport_local_iff (H:=H) (p:=p) huv
        (fun r hr => hc r ⟨hu.1.trans hr.1,hr.2.trans hv.2⟩)
        (fun r hr => hd r ⟨hu.1.trans hr.1,hr.2.trans hv.2⟩)
        (fun _ hr => hsub ⟨hu'.1.trans_le hr.1,hr.2.trans_lt hv'.2⟩)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht')]
      with s hs hs'
    rcases le_total t s with h | h
    · exact loc ht hs ht' hs' h
    exact (loc hs ht hs' ht' h).symm
  obtain ⟨U,V,hU,hV,hu,hv,hsep⟩ := t2_separation he
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [h₁.eventually (hU.eventually_mem hu),h₂.eventually (hV.eventually_mem hv)]
      with s hs hs'
  have hn : c s ≠ d s := fun h => Set.disjoint_left.mp hsep hs
    (by change (c s).1.1 ∈ V; rw [h];exact hs')
  exact iff_of_false (fun h => he (congrArg (fun q : (M × SpaceTimeModel) × SpaceTimeModel => q.1.1) h)) hn

theorem generator_transport_unique (hc : ∀ t ∈ Icc a b, H.GeneratorTransportAt c t)
    (hd : ∀ t ∈ Icc a b, H.GeneratorTransportAt d t) (ht : t ∈ Icc a b) (he : c t = d t) :
    EqOn c d (Icc a b) := by
  intro s hs
  have h := isPreconnected_Icc.induction₂ (fun u v => c u = d u ↔ c v = d v)
    (fun _ hu => transport_uniq_near hc hd hu)
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) ht hs
  exact h.mp he

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.generator_transport_out_in
#print axioms EMClassification.ClassificationInput.generator_transport_unique