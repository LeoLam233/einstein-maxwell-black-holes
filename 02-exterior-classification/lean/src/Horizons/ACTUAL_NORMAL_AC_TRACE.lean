import GEODESIC_ACTUAL_NORMAL_COMPARISON_R3
import TOD6_HORIZON_ACTUAL_NORMAL_BARRIER_ABSOLUTELY_CONTINUOUS
import TOD6_HORIZON_ACTUAL_NORMAL_WORLD_COMPACT_LIPSCHITZ_R3

open Set Filter Function MeasureTheory Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- A local causal trace in its genuine normal box with the
chart derivative required only almost everywhere. -/
structure ChartLipschitzCausalTrace (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel)
    (z : SpaceTimeModel) (R : ℝ) (c : ℝ → SpaceTimeModel) (a b : ℝ) : Prop where
  lipschitz : ∃ K : NNReal, LipschitzOnWith K c (Icc a b)
  buffer : ∃ r < R, MapsTo c (Icc a b) (closedBall z r)
  jet : ∀ᵐ t ∂volume, t ∈ Ioo a b → ∃ w, HasDerivAt c w t ∧ ChartCausal G V (c t) w

theorem ChartLipschitzCausalTrace.continuous
    {G : Cov2} {V : SpaceTimeModel → SpaceTimeModel} {z : SpaceTimeModel}
    {R a b : ℝ} {c : ℝ → SpaceTimeModel} (h : ChartLipschitzCausalTrace G V z R c a b) :
    ContinuousOn c (Icc a b) := by
  obtain ⟨_,hK⟩ := h.lipschitz
  exact hK.continuousOn

theorem ChartLipschitzCausalTrace.maps
    {G : Cov2} {V : SpaceTimeModel → SpaceTimeModel} {z : SpaceTimeModel}
    {R a b : ℝ} {c : ℝ → SpaceTimeModel} (h : ChartLipschitzCausalTrace G V z R c a b) :
    MapsTo c (Icc a b) (ball z R) := by
  obtain ⟨_,hR,hMap⟩ := h.buffer
  exact fun _ hx => closedBall_subset_ball hR (hMap hx)

namespace ActualNormalBox
variable {G : Cov2} {O : Set SpaceTimeModel} {V : SpaceTimeModel → SpaceTimeModel}
    {z : SpaceTimeModel} {A : ActualChartIVP G O z} (B : ActualNormalBox A)
    {x y v : SpaceTimeModel} {c : ℝ → SpaceTimeModel} {a b : ℝ}

/-- If an actual causal piece starts strictly inside a forward cone,
the whole piece stays strictly inside that cone. This uses the first
variation of squared geodesic length, not a coordinate convexity
assumption about the variable metric. -/
theorem ac_trace_inside (C : ChartCone G O V) (hx : x ∈ Metric.ball z B.r)
    (hc : ChartLipschitzCausalTrace G V z B.r c a b)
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
  have hAC (r : ℝ) (hr : r ∈ Icc a b) : AbsolutelyContinuousOnInterval F a r := by
    obtain ⟨R,hR,hcR⟩ := hc.buffer
    obtain ⟨K,hK⟩ := B.world_terminal_lipschitz_closed_ball hx hR
    obtain ⟨U,hU⟩ := hc.lipschitz
    have hL := hK.comp hU hcR
    have hL' : LipschitzOnWith (K*U) F (uIcc a r) := by
      rw [uIcc_of_le hr.1]
      exact hL.mono (Icc_subset_Icc le_rfl hr.2)
    exact hL'.absolutelyContinuousOnInterval
  have hd : ∀ᵐ r ∂volume, r ∈ Ioo a b → F r < 0 → H r < 0 → deriv F r ≤ 0 := by
    filter_upwards [hc.jet] with r hJ
    intro hr h h'
    obtain ⟨w,hw,hf⟩ := hJ hr
    have hi := Ioo_subset_Icc_self hr
    have hu : ChartTimelike G V (c r) (W r) := ⟨hstrict r hi h,h'⟩
    have hp : chartB G (c r) (W r) w < 0 :=
      lt_of_eq_of_lt ((C.metric _ (hO hi)).2.2 _ _) (C.future_pair (hO hi) hf hu)
    rw [(B.world_jet C.spray C.metric hx (hc.maps hi) hw).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hp.le
  have hfa : F a < 0 := h0.1
  have hha : H a < 0 := hstart.2
  have h := actual_future_barrier_absolutely_continuous (F:=F) (H:=H) hF hH hfa hha hne hAC hd t ht
  exact (B.timelike_tip_iff C hx (hc.maps ht)).mp ⟨hstrict t ht h.1,h.2⟩

/-- Push the centre slightly to the past, apply strict persistence,
then take a true limit in the original chart. This proves the weak
closed-cone assertion even if the curve has no initial derivative. -/
theorem ac_trace_closed_cone (C : ChartCone G O V)
    (hc : ChartLipschitzCausalTrace G V z B.r c a b)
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
    hp0.mono (fun _ h => B.ac_trace_inside C h.1 hc h.2 t ht)
  exact ⟨le_of_tendsto hW (hneg.mono (fun _ h => h.1.le)),
    le_of_tendsto hT (hneg.mono (fun _ h => h.2.le))⟩

theorem ac_trace_log_causal (C : ChartCone G O V)
    (hc : ChartLipschitzCausalTrace G V z B.r c a b)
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
  obtain ⟨h0,h1⟩ := B.ac_trace_closed_cone C hc ht
  exact ⟨h0,lt_of_le_of_ne h1 (C.pair_ne_zero ho hv h0 (C.time _ ho))⟩

end ActualNormalBox
end
end EMClassification
#print axioms EMClassification.ActualNormalBox.ac_trace_inside
#print axioms EMClassification.ActualNormalBox.ac_trace_closed_cone
#print axioms EMClassification.ActualNormalBox.ac_trace_log_causal
