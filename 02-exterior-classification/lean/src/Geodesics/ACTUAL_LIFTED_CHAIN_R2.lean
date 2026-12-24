import GEODESIC_ACTUAL_NORMAL_STATION
import CAUSAL_ACTUAL_COVER_ORDERED_PARAMETER_REACH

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

namespace NormalStation
variable (D : H.NormalStation x0) {x y : actualPathClassCover x0}

noncomputable abbrev chart := extChartAt STModel D.center
noncomputable abbrev z := D.chart D.center
noncomputable def coord (x : actualPathClassCover x0) := D.chart (H.coverPoint x0 x)
noncomputable abbrev G := coordTensor H.g D.center
noncomputable abbrev V := writtenTime H.timeDirection D.center

theorem cone : ChartCone D.G D.O D.V :=
  actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous
    H.timelike_direction D.center D.sub

theorem point (hx : x ∈ D.site) : D.coord x ∈ Metric.ball D.z D.B.r :=
  Metric.ball_subset_ball D.small.le (D.mem x hx).2

theorem at_source (hx : x ∈ D.site) : H.coverPoint x0 x ∈ D.chart.source := (D.mem x hx).1

theorem base (hx : x ∈ D.site) : D.chart.symm (D.coord x) = H.coverPoint x0 x :=
  D.chart.left_inv (D.at_source hx)

theorem terminal_small (hx : x ∈ D.site) (hy : y ∈ D.site) :
    ‖D.B.tip (D.coord x) (D.coord y)‖ < D.B.δ :=
  D.terminal _ (D.mem x hx).2 _ (D.mem y hy).2

theorem coord_inj : InjOn D.coord D.site := by
  intro x hx y hy he
  exact (D.back x hx).symm.trans ((congrArg D.lift he).trans (D.back y hy))

theorem coord_cont : ContinuousOn D.coord D.site :=
  (continuousOn_extChartAt D.center).comp (H.coverPoint_continuous x0).continuousOn
    (fun _ hx => D.at_source hx)

theorem strict_log (hx : x ∈ D.site) (hy : y ∈ D.site)
    (h : ChartTimelike D.G D.V (D.coord x) (D.B.log (D.coord x) (D.coord y))) :
    H.coverStrict x0 x y := by
  have hp := actualNormal_timelike H.g H.timeDirection D.center D.sub D.B D.cone
    (D.point hx) (D.point hy) h
  change TimelikePiece H.g H.timeDirection (D.chart.symm (D.coord x))
    (D.chart.symm (D.coord y)) at hp
  rw [D.base hx,D.base hy] at hp
  exact (D.strict x hx y hy).mpr (Relation.TransGen.single hp)

theorem segment (c : ℝ → M) (d : ℝ → actualPathClassCover x0) (a b : ℝ) (hab : a ≤ b)
    (hm : MapsTo d (Icc a b) D.site) (he : EqOn c (H.coverPoint x0 ∘ d) (Icc a b))
    (hc : ContinuousOn c (Icc a b))
    (hv : ∀ t ∈ Ioo a b, MDifferentiableAt RModel STModel c t ∧
      FutureCausal H.g H.timeDirection (c t) (velocity c t))
    (hne : d a ≠ d b) :
    ChartCausal D.G D.V (D.coord (d a)) (D.B.log (D.coord (d a)) (D.coord (d b))) := by
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have hf : MapsTo c (Icc a b) (D.chart.source ∩ D.chart ⁻¹' Metric.ball D.z D.B.r) := by
    intro t ht
    rw [he ht]
    exact ⟨D.at_source (hm ht),D.point (hm ht)⟩
  have ht := actualChartCausalTrace H.g H.timeDirection D.center _ c a b hf hc hv
  have hz (t : ℝ) (h : t ∈ Icc a b) : (D.chart ∘ c) t = D.coord (d t) :=
    congrArg D.chart (he h)
  have hn : (D.chart ∘ c) a ≠ (D.chart ∘ c) b := by
    rw [hz a ha,hz b hb]
    exact fun h => hne (D.coord_inj (hm ha) (hm hb) h)
  have h := D.B.trace_log_causal D.cone ht hb hn
  rwa [hz a ha,hz b hb] at h

end NormalStation

/-- Each edge retains its particular chart, the true projected
causal link and the actual future logarithm. -/
structure NormalLeg (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside)
    (x y : actualPathClassCover x0) where
  D : H.NormalStation x0
  src : x ∈ D.site
  dst : y ∈ D.site
  causal : ChartCausal D.G D.V (D.coord x) (D.B.log (D.coord x) (D.coord y))
  link : H.coverReach x0 x y

variable (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside)

abbrev normalChain := Relation.ReflTransGen (fun x y => Nonempty (H.NormalLeg x0 x y))

theorem normalChain_piece {x y : actualPathClassCover x0}
    (h : ActualCoverProjectedPiece H.g H.timeDirection H.outside (actualPathClassProjection x0) x y) :
    H.normalChain x0 x y := by
  obtain ⟨c,d,h0,h1,hd,he,hc,hv⟩ := h
  choose D hD using H.normalStation_exists x0
  rw [←h0,←h1]
  apply actual_interval_local_to_global (H.normalChain x0)
    (fun _ => Relation.ReflTransGen.refl) (fun _ _ _ => Relation.ReflTransGen.trans)
    (fun z => (D z).site) (fun z => (D z).openSite) hD d hd
  intro z a b ha hb hab hm
  by_cases hne : d a = d b
  · rw [hne]
  have hsub : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha hb
  have hsub' : Ioo a b ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo ha hb
  have ha' := left_mem_Icc.mpr hab.le
  have hb' := right_mem_Icc.mpr hab.le
  have hlog := (D z).segment c d a b hab.le hm (fun _ ht => he (hsub ht))
    (hc.mono hsub) (fun t ht => hv t (hsub' ht)) hne
  have hj := actualCoverProjectedReach_orderedParameters H.g H.timeDirection H.outside
    (actualPathClassProjection x0) c d hd he hc hv (hsub ha') (hsub hb') hab.le
  exact Relation.ReflTransGen.single ⟨⟨D z,hm ha',hm hb',hlog,hj⟩⟩

theorem normalChain_reach {x y : actualPathClassCover x0} (h : H.coverReach x0 x y) :
    H.normalChain x0 x y := by
  change Relation.ReflTransGen
    (ActualCoverProjectedPiece H.g H.timeDirection H.outside (actualPathClassProjection x0)) x y at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih => exact Relation.ReflTransGen.trans ih (H.normalChain_piece x0 e)

end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.NormalStation.cone
#print axioms EMClassification.ClassificationInput.NormalStation.point
#print axioms EMClassification.ClassificationInput.NormalStation.coord_inj
#print axioms EMClassification.ClassificationInput.NormalStation.strict_log
#print axioms EMClassification.ClassificationInput.NormalStation.segment
#print axioms EMClassification.ClassificationInput.normalChain_piece
#print axioms EMClassification.ClassificationInput.normalChain_reach
