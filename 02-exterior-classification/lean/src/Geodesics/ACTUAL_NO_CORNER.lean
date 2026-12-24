import GEODESIC_ACTUAL_LIGHT_CHAIN
import GEODESIC_ACTUAL_CORNER_COVECTORS
import GEODESIC_ACTUAL_LIFTED_ENDPOINT_JET

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

theorem actual_pair_tendsto₂ {E T Z : Type*} [TopologicalSpace E] [TopologicalSpace Z]
    (f : E → E → Z) {x y : E} {a b : T → E} {I : Filter T}
    (ha : Tendsto a I (𝓝 x)) (hb : Tendsto b I (𝓝 y))
    (hf : ContinuousAt (fun w : E × E => f w.1 w.2) (x,y)) :
    Tendsto (fun r => f (a r) (b r)) I (𝓝 (f x y)) :=
  hf.tendsto.comp (ha.prodMk_nhds hb)

end EMClassification

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput


variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y z : actualPathClassCover x0}

namespace NormalLeg
variable (L : H.NormalLeg x0 x y)

/-- The logarithm of a small perturbation of a causal leg has the
same time orientation. A negative world function then suffices. -/
theorem strict_of_near_negative {a b : ℝ → actualPathClassCover x0}
    (ha : Tendsto a (𝓝[>] 0) (𝓝 x)) (hb : Tendsto b (𝓝[>] 0) (𝓝 y))
    (hn : ∀ᶠ t in 𝓝[>] (0:ℝ), L.D.B.world (L.D.coord (a t)) (L.D.coord (b t)) < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), H.coverStrict x0 (a t) (b t) := by
  let D := L.D
  have hax : Tendsto (D.coord ∘ a) (𝓝[>] 0) (𝓝 (D.coord x)) :=
    (D.coord_cont.continuousAt (D.openSite.mem_nhds L.src)).tendsto.comp ha
  have hby : Tendsto (D.coord ∘ b) (𝓝[>] 0) (𝓝 (D.coord y)) :=
    (D.coord_cont.continuousAt (D.openSite.mem_nhds L.dst)).tendsto.comp hb
  have hma := ha.eventually (D.openSite.eventually_mem L.src)
  have hmb := hb.eventually (D.openSite.eventually_mem L.dst)
  have hO : ∀ᶠ t in 𝓝[>] (0:ℝ), (D.coord ∘ a) t ∈ D.O :=
    hma.mono (fun _ h => D.B.point_mem (D.point h))
  have hlog := actual_pair_tendsto₂ D.B.log hax hby (D.B.log_continuous L.src_mem L.dst_mem)
  have htime := D.cone.pair_tendsto (D.B.point_mem L.src_mem) hax hO hlog
  filter_upwards [hma,hmb,hn,htime.eventually (gt_mem_nhds L.causal.2)] with t h₁ h₂ hf ht
  exact D.strict_log h₁ h₂ ⟨hf,ht⟩

theorem world_at_end {w : TVec (H.coverPoint x0 y)} {c : ℝ → actualPathClassCover x0}
    (h : H.CoverJet x0 y w c) :
    HasDerivAt (fun t => L.D.B.world (L.D.coord x) (L.D.coord (c t)))
      (2 * H.g (H.coverPoint x0 y) L.k1 w) 0 := by
  have hy : (L.D.coord ∘ c) 0 ∈ Metric.ball L.D.z L.D.B.r := by
    rw [comp_apply,h.val]
    exact L.dst_mem
  have hd := L.D.B.world_jet L.D.cone.spray L.D.cone.metric L.src_mem hy (h.coord L.D L.dst)
  have hz : (L.D.coord ∘ c) 0 = L.D.coord y := congrArg L.D.coord h.val
  rw [hz] at hd
  have he : chartB L.D.G (L.D.coord y) L.v1 (chartForward L.D.center (H.coverPoint x0 y) w)
      = H.g (H.coverPoint x0 y) L.k1 w :=
    chartB_read_right H.g L.D.center _ (L.D.at_source L.dst) _ _
  rw [← he]
  exact hd

/-- Reading the reversed logarithm supplies the minus sign in the
initial-endpoint first variation without a choice of affine frame. -/
theorem world_at_start {w : TVec (H.coverPoint x0 x)} {c : ℝ → actualPathClassCover x0}
    (h : H.CoverJet x0 x w c) :
    HasDerivAt (fun t => L.D.B.world (L.D.coord y) (L.D.coord (c t)))
      (2 * -H.g (H.coverPoint x0 x) L.k0 w) 0 := by
  have hx : (L.D.coord ∘ c) 0 ∈ Metric.ball L.D.z L.D.B.r := by
    rw [comp_apply,h.val]
    exact L.src_mem
  have hd := L.D.B.world_jet L.D.cone.spray L.D.cone.metric L.dst_mem hx (h.coord L.D L.src)
  have ht : L.D.B.tip (L.D.coord y) (L.D.coord x) = -L.v0 := by
    have hv := L.D.B.reverse_log L.D.cone.spray L.dst_mem L.src_mem
      (L.D.terminal_small L.dst L.src)
    change L.v0 = -L.D.B.tip (L.D.coord y) (L.D.coord x) at hv
    rw [hv,neg_neg]
  have he : chartB L.D.G (L.D.coord x) L.v0 (chartForward L.D.center (H.coverPoint x0 x) w)
      = H.g (H.coverPoint x0 x) L.k0 w :=
    chartB_read_right H.g L.D.center _ (L.D.at_source L.src) _ _
  have hz : (L.D.coord ∘ c) 0 = L.D.coord x := congrArg L.D.coord h.val
  rw [hz,ht,map_neg,neg_apply] at hd
  rw [← he]
  exact hd

theorem shorten_end {w : TVec (H.coverPoint x0 y)} {c : ℝ → actualPathClassCover x0}
    (hn : L.world = 0) (h : H.CoverJet x0 y w c)
    (hw : H.g (H.coverPoint x0 y) L.k1 w < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), H.coverStrict x0 x (c t) := by
  have hy : Tendsto c (𝓝[>] 0) (𝓝 y) := by
    have hu : Tendsto c (𝓝[>] 0) (𝓝 (c 0)) := h.cont.continuousWithinAt
    rwa [h.val] at hu
  refine L.strict_of_near_negative (a:=fun _ => x) tendsto_const_nhds hy ?_
  exact actual_negative_to_right (L.world_at_end h) (by rw [h.val];exact hn)
    (mul_neg_of_pos_of_neg (by norm_num) hw)

theorem shorten_start {w : TVec (H.coverPoint x0 x)} {c : ℝ → actualPathClassCover x0}
    (hn : L.world = 0) (h : H.CoverJet x0 x w c)
    (hw : 0 < H.g (H.coverPoint x0 x) L.k0 w) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), H.coverStrict x0 (c t) y := by
  have hx : Tendsto c (𝓝[>] 0) (𝓝 x) := by
    have hu : Tendsto c (𝓝[>] 0) (𝓝 (c 0)) := h.cont.continuousWithinAt
    rwa [h.val] at hu
  have hh := actual_negative_to_right (L.world_at_start h)
    (by rw [h.val];exact (L.D.B.world_symm L.D.cone.spray L.D.cone.metric
      L.src_mem L.dst_mem (L.D.terminal_small L.src L.dst)).trans hn)
    (mul_neg_of_pos_of_neg (by norm_num) (neg_neg_of_pos hw))
  refine L.strict_of_near_negative (b:=fun _ => y) hx tendsto_const_nhds ?_
  filter_upwards [h.nearby L.D L.src,hh] with t ht hneg
  exact lt_of_eq_of_lt (L.D.B.world_symm L.D.cone.spray L.D.cone.metric
    L.dst_mem (L.D.point ht) (L.D.terminal_small L.dst ht)) hneg

/-- Two actual adjacent null links with no overall strict shortcut
have exactly matching physical tangent rays at their shared event. -/
theorem no_corner (K : H.NormalLeg x0 y z) (hl : L.world = 0)
    (hk : K.world = 0) (hn : ¬ H.coverStrict x0 x z) :
    ∃ r : ℝ, 0 < r ∧ K.k0 = r • L.k1 := by
  apply actual_corner_positive H.g H.lorentz H.timeDirection _ _ _ L.k1_causal K.k0_causal
  intro w h₁ h₂
  obtain ⟨c,hc⟩ := L.D.any_jet L.dst w
  obtain ⟨_,hL,hK⟩ := ((L.shorten_end hl hc h₁).and (K.shorten_start hk hc h₂)).exists
  exact hn (Relation.TransGen.trans hL hK)

end NormalLeg
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.NormalLeg.strict_of_near_negative
#print axioms EMClassification.ClassificationInput.NormalLeg.world_at_end
#print axioms EMClassification.ClassificationInput.NormalLeg.world_at_start
#print axioms EMClassification.ClassificationInput.NormalLeg.shorten_end
#print axioms EMClassification.ClassificationInput.NormalLeg.shorten_start
#print axioms EMClassification.ClassificationInput.NormalLeg.no_corner
