import GEODESIC_ACTUAL_NORMAL_ORIENTATION_R2

open Set Filter
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The data of a true weak causal piece in one chart. Its endpoints
are only continuous. Subsequent results work with these actual pieces,
so a limiting tangent or smooth-limit hypothesis is unnecessary. -/
structure ChartCausalTrace (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel)
    (U : Set SpaceTimeModel) (c : ℝ → SpaceTimeModel) (a b : ℝ) : Prop where
  continuous : ContinuousOn c (Icc a b)
  maps : MapsTo c (Icc a b) U
  jet : ∀ t ∈ Ioo a b, ∃ w, HasDerivAt c w t ∧ ChartCausal G V (c t) w

theorem actual_pair_right {E T Z : Type*} [TopologicalSpace E] [TopologicalSpace T]
    [TopologicalSpace Z] (f : E → E → Z) {x : E} {c : T → E} {I : Set T}
    (hc : ContinuousOn c I)
    (hf : ∀ t ∈ I, ContinuousAt (fun w : E × E => f w.1 w.2) (x,c t)) :
    ContinuousOn (fun r => f x (c r)) I := by
  have hpair : ContinuousOn (fun r => (x,c r)) I := continuousOn_const.prodMk hc
  exact fun r hr => (hf r hr).tendsto.comp (hpair r hr)

theorem actual_pair_left {E T Z : Type*} [TopologicalSpace E] [TopologicalSpace Z]
    (f : E → E → Z) {x y : E} {c : T → E} {I : Filter T}
    (hc : Tendsto c I (𝓝 x)) (hf : ContinuousAt (fun w : E × E => f w.1 w.2) (x,y)) :
    Tendsto (fun r => f (c r) y) I (𝓝 (f x y)) := by
  have hpair : Tendsto (fun s => (c s,y)) I (𝓝 (x,y)) := hc.prodMk_nhds tendsto_const_nhds
  exact hf.tendsto.comp hpair

namespace ActualNormalBox
variable {G : Cov2} {O : Set SpaceTimeModel} {V : SpaceTimeModel → SpaceTimeModel}
    {z : SpaceTimeModel} {A : ActualChartIVP G O z} (B : ActualNormalBox A)
    {x y v : SpaceTimeModel} {c : ℝ → SpaceTimeModel} {a b : ℝ}

/-- If an actual causal piece starts strictly inside a forward cone,
the whole piece stays strictly inside that cone. This uses the first
variation of squared geodesic length, not a coordinate convexity
assumption about the variable metric. -/
theorem trace_inside (C : ChartCone G O V) (hx : x ∈ Metric.ball z B.r)
    (hc : ChartCausalTrace G V (Metric.ball z B.r) c a b)
    (h0 : ChartTimelike G V x (B.log x (c a))) :
    ∀ t ∈ Icc a b, ChartTimelike G V x (B.log x (c t)) := by
  intro t ht
  have hab := ht.1.trans ht.2
  let F := fun r => B.world x (c r)
  let W := fun r => B.tip x (c r)
  let H := fun r => chartB G (c r) (W r) (V (c r))
  have hF : ContinuousOn F (Icc a b) :=
    actual_pair_right B.world hc.continuous (fun _ hr => B.world_continuous C.metric hx (hc.maps hr))
  have hW : ContinuousOn W (Icc a b) :=
    actual_pair_right B.tip hc.continuous (fun _ hr => B.tip_continuous hx (hc.maps hr))
  have hO : MapsTo c (Icc a b) O := fun _ hr => B.point_mem (hc.maps hr)
  have hH : ContinuousOn H (Icc a b) := C.time_trace hc.continuous hO hW
  have hstart := (B.timelike_tip_iff C hx (hc.maps (left_mem_Icc.mpr hab))).mpr h0
  have hstrict (r : ℝ) (hr : r ∈ Icc a b) (h : F r < 0) :
      chartB G (c r) (W r) (W r) < 0 :=
    lt_of_eq_of_lt (B.tip_square C.metric hx (hc.maps hr)) h
  have hne (r : ℝ) (hr : r ∈ Icc a b) (h : F r < 0) : H r ≠ 0 := by
    have hn : W r ≠ 0 := by
      intro he
      have hbad := hstrict r hr h
      rw [he,map_zero] at hbad
      exact lt_irrefl _ hbad
    exact C.pair_ne_zero (hO hr) hn (hstrict r hr h).le (C.time _ (hO hr))
  have hd (r : ℝ) (hr : r ∈ Ioo a b) (h : F r < 0) (h' : H r < 0) :
      ∃ d < 0, HasDerivAt F d r := by
    obtain ⟨w,hw,hf⟩ := hc.jet r hr
    have hi := Ioo_subset_Icc_self hr
    have hu : ChartTimelike G V (c r) (W r) := ⟨hstrict r hi h,h'⟩
    have hp : chartB G (c r) (W r) w < 0 :=
      lt_of_eq_of_lt ((C.metric _ (hO hi)).2.2 _ _) (C.future_pair (hO hi) hf hu)
    exact ⟨_,mul_neg_of_pos_of_neg (by norm_num : (0:ℝ)<2) hp,
      B.world_jet C.spray C.metric hx (hc.maps hi) hw⟩
  have hfa : F a < 0 := h0.1
  have hha : H a < 0 := hstart.2
  have h := actual_future_barrier (F:=F) (H:=H) hF hH hfa hha hne hd t ht
  exact (B.timelike_tip_iff C hx (hc.maps ht)).mp ⟨hstrict t ht h.1,h.2⟩

/-- Push the centre slightly to the past, apply strict persistence,
then take a true limit in the original chart. This proves the weak
closed-cone assertion even if the curve has no initial derivative. -/
theorem trace_closed_cone (C : ChartCone G O V)
    (hc : ChartCausalTrace G V (Metric.ball z B.r) c a b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    B.world (c a) (c t) ≤ 0 ∧
      chartB G (c a) (B.log (c a) (c t)) (V (c a)) ≤ 0 := by
  have ha := hc.maps (left_mem_Icc.mpr (ht.1.trans ht.2))
  have hy := hc.maps ht
  obtain ⟨p,hp,hp0⟩ := B.earlier_centres C ha
  have hW := actual_pair_left B.world hp (B.world_continuous C.metric ha hy)
  have hV := actual_pair_left B.log hp (B.log_continuous ha hy)
  have hO : ∀ᶠ s in 𝓝[>] 0, p s ∈ O := hp0.mono (fun _ h => B.point_mem h.1)
  have hT := C.pair_tendsto (B.point_mem ha) hp hO hV
  have hneg : ∀ᶠ s in 𝓝[>] 0, ChartTimelike G V (p s) (B.log (p s) (c t)) :=
    hp0.mono (fun _ h => B.trace_inside C h.1 hc h.2 t ht)
  exact ⟨le_of_tendsto hW (hneg.mono (fun _ h => h.1.le)),
    le_of_tendsto hT (hneg.mono (fun _ h => h.2.le))⟩

theorem trace_log_causal (C : ChartCone G O V)
    (hc : ChartCausalTrace G V (Metric.ball z B.r) c a b)
    {t : ℝ} (ht : t ∈ Icc a b) (hne : c a ≠ c t) :
    ChartCausal G V (c a) (B.log (c a) (c t)) := by
  have ha := hc.maps (left_mem_Icc.mpr (ht.1.trans ht.2))
  have ho := B.point_mem ha
  have hv : B.log (c a) (c t) ≠ 0 := by
    intro hz
    have h := B.log_right ha (hc.maps ht)
    have hm := B.log_domain ha (hc.maps ht)
    rw [hz] at h hm
    exact hne ((A.exp_zero C.spray hm).symm.trans h)
  obtain ⟨h0,h1⟩ := B.trace_closed_cone C hc ht
  exact ⟨h0,lt_of_le_of_ne h1 (C.pair_ne_zero ho hv h0 (C.time _ ho))⟩

theorem causal_along (C : ChartCone G O V) (hx : x ∈ Metric.ball z B.r)
    (hv : ‖v‖ < B.δ) (h : ChartCausal G V x v) :
    ∀ t ∈ Icc (0:ℝ) 1, ChartCausal G V (A.unitArc (x,v) t).1 (A.unitArc (x,v) t).2 := by
  let c := A.unitArc (x,v)
  let p := fun t => (c t).1
  let w := fun t => (c t).2
  let H := fun t => chartB G (p t) (w t) (V (p t))
  have hsub : Icc (0:ℝ) 1 ⊆ Icc (-1:ℝ) 1 := Icc_subset_Icc (by norm_num) le_rfl
  have hm := (B.src x hx v hv).2
  have hc := A.unitArc_true hm
  have hO : MapsTo p (Icc (0:ℝ) 1) O := fun _ ht => (hc _ (hsub ht)).1
  have hcc : ContinuousOn c (Icc (0:ℝ) 1) :=
    fun _ ht => (hc _ (hsub ht)).2.continuousAt.continuousWithinAt
  have hh : ContinuousOn H (Icc (0:ℝ) 1) := C.time_trace hcc.fst hO hcc.snd
  have hq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : chartB G (p t) (w t) (w t) ≤ 0 :=
    le_of_eq_of_le (B.energy_at C.metric hx hv ht) h.1
  have hne (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : H t ≠ 0 :=
    C.pair_ne_zero (hO ht) (A.unitArc_nonstop C.spray hm h.nonzero ht)
      (hq t ht) (C.time _ (hO ht))
  have h0 : H 0 < 0 := by
    simp only [H,p,w,c,A.unitArc_zero]
    exact h.2
  exact fun t ht => ⟨hq t ht,actual_interval_sign hh hne (left_mem_Icc.mpr zero_le_one) h0 t ht⟩

end ActualNormalBox
end
end EMClassification
#print axioms EMClassification.ActualNormalBox.trace_inside
#print axioms EMClassification.ActualNormalBox.trace_closed_cone
#print axioms EMClassification.ActualNormalBox.trace_log_causal
#print axioms EMClassification.ActualNormalBox.causal_along
