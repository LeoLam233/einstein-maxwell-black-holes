import GEODESIC_ACTUAL_SPRAY_UNIQUENESS_R2
import GEODESIC_ACTUAL_NORMAL_RADIAL_R2
import GEODESIC_ACTUAL_NORMAL_WORLD_R4
import GEODESIC_ACTUAL_NORMAL_BARRIER_R2
import GEODESIC_ACTUAL_CHART_CONE_R2
import GEODESIC_ACTUAL_NORMAL_SHIFT

open Set Filter
open scoped Topology
namespace EMClassification

theorem trueGeodesicArc_unique_back {G : Cov2} {O : Set SpaceTimeModel}
    (hG : RegularSpray G O) {f g : ℝ → GeodesicState} {a b : ℝ}
    (hf : TrueGeodesicArc G O f (Icc a b)) (hg : TrueGeodesicArc G O g (Icc a b))
    (ha : f b = g b) : EqOn f g (Icc a b) := by
  have hfc : ContinuousOn f (Icc a b) :=
    fun _ h => (hf _ h).2.continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Icc a b) :=
    fun _ h => (hg _ h).2.continuousAt.continuousWithinAt
  let K := f '' Icc a b ∪ g '' Icc a b
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hfc).union
    (isCompact_Icc.image_of_continuousOn hgc)
  have hL : LocallyLipschitzOn K (geodesicField G) := by
    intro x hx
    have hxO : x.1 ∈ O := by
      rcases hx with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
      · exact (hf t ht).1
      · exact (hg t ht).1
    obtain ⟨L,U,hU,hLU⟩ := (hG x hxO).exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hLU⟩
  obtain ⟨L,hL'⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK hL
  refine ODE_solution_unique_of_mem_Icc_left
    (v:=fun _ => geodesicField G) (s:=fun _ => K) (fun _ _ => hL')
    hfc ?_ ?_ hgc ?_ ?_ ha
  · exact fun t ht => (hf t (Ioc_subset_Icc_self ht)).2.hasDerivWithinAt
  · exact fun t ht => Or.inl ⟨t,Ioc_subset_Icc_self ht,rfl⟩
  · exact fun t ht => (hg t (Ioc_subset_Icc_self ht)).2.hasDerivWithinAt
  · exact fun t ht => Or.inr ⟨t,Ioc_subset_Icc_self ht,rfl⟩

/-- An initially nonzero geodesic velocity cannot stop at an
intermediate time: backward uniqueness would give the constant arc. -/
theorem TrueGeodesicArc.velocity_ne_zero {G : Cov2} {O : Set SpaceTimeModel}
    (hG : RegularSpray G O) {c : ℝ → GeodesicState} {a b t : ℝ}
    (hc : TrueGeodesicArc G O c (Icc a b)) (h0 : (c a).2 ≠ 0)
    (ht : t ∈ Icc a b) : (c t).2 ≠ 0 := by
  intro h
  let d := fun _ : ℝ => ((c t).1,(0:SpaceTimeModel))
  have hd : TrueGeodesicArc G O d (Icc a t) := constant_geodesic G (hc t ht).1 _
  have hc' : TrueGeodesicArc G O c (Icc a t) :=
    fun r hr => hc r (Icc_subset_Icc le_rfl ht.2 hr)
  have he : c t = d t := Prod.ext rfl h
  exact h0 (congrArg Prod.snd (trueGeodesicArc_unique_back hG hc' hd he (left_mem_Icc.mpr ht.1)))

theorem ActualChartIVP.unitArc_nonstop {G : Cov2} {O : Set SpaceTimeModel}
    {z : SpaceTimeModel} (A : ActualChartIVP G O z) (hG : RegularSpray G O)
    {x v : SpaceTimeModel} (hm : (x,v) ∈ A.domain) (hv : v ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (A.unitArc (x,v) t).2 ≠ 0 := by
  have hc : TrueGeodesicArc G O (A.unitArc (x,v)) (Icc 0 1) :=
    fun s hs => A.unitArc_true hm s (Icc_subset_Icc (by norm_num) le_rfl hs)
  exact TrueGeodesicArc.velocity_ne_zero hG hc (by rw [A.unitArc_zero];exact hv) ht

end EMClassification

open Set Filter
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

variable {G : Cov2} {O : Set SpaceTimeModel} {V : SpaceTimeModel → SpaceTimeModel}
    {x k v : SpaceTimeModel}

theorem ChartTimelike.toCausal (hv : ChartTimelike G V x v) :
    ChartCausal G V x v := ⟨hv.1.le,hv.2⟩

theorem ChartTimelike.scale (hv : ChartTimelike G V x v) {s : ℝ} (hs : 0 < s) :
    ChartTimelike G V x (s • v) := by
  refine ⟨?_,?_⟩
  · simpa only [map_smul,smul_apply,smul_eq_mul] using
      mul_neg_of_pos_of_neg hs (mul_neg_of_pos_of_neg hs hv.1)
  · simpa only [map_smul,smul_apply,smul_eq_mul] using mul_neg_of_pos_of_neg hs hv.2

theorem ChartCone.small_time (C : ChartCone G O V) (hx : x ∈ O)
    {δ : ℝ} (hδ : 0 < δ) : ∃ w, ‖w‖ < δ ∧ ChartTimelike G V x w := by
  have h : Continuous (fun s : ℝ => ‖s • V x‖) := (continuous_id.smul continuous_const).norm
  have hm : ∀ᶠ s in 𝓝[>] (0:ℝ), ‖s • V x‖ < δ :=
    (h.continuousAt.eventually (gt_mem_nhds (by simpa using hδ))).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,hsm⟩ := (hpos.and hm).exists
  have hv : ChartTimelike G V x (V x) := ⟨C.time x hx,C.time x hx⟩
  exact ⟨s • V x,hsm,hv.scale hs⟩

theorem ChartCone.pair_tendsto (C : ChartCone G O V)
    {D : Type*} {f : Filter D} {p w : D → SpaceTimeModel} (hx : x ∈ O)
    (hp : Tendsto p f (𝓝 x)) (hO : ∀ᶠ s in f, p s ∈ O) (hw : Tendsto w f (𝓝 v)) :
    Tendsto (fun t => chartB G (p t) (w t) (V (p t))) f (𝓝 (chartB G x v (V x))) :=
  chartB_tendsto (C.metric _ hx).1 hp hw ((C.continuous x hx).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hp,hO⟩))

theorem ChartCone.timelike_eventually (C : ChartCone G O V)
    {D : Type*} {f : Filter D} {p w : D → SpaceTimeModel} (hx : x ∈ O)
    (hp : Tendsto p f (𝓝 x)) (hO : ∀ᶠ s in f, p s ∈ O) (hw : Tendsto w f (𝓝 v))
    (hv : ChartTimelike G V x v) :
    ∀ᶠ t in f, ChartTimelike G V (p t) (w t) :=
  ((chartB_tendsto (C.metric _ hx).1 hp hw hw).eventually (gt_mem_nhds hv.1)).and
    ((C.pair_tendsto hx hp hO hw).eventually (gt_mem_nhds hv.2))

theorem ChartCone.time_trace (C : ChartCone G O V) {I : Set ℝ}
    {p w : ℝ → SpaceTimeModel} (hp : ContinuousOn p I) (hO : MapsTo p I O)
    (hw : ContinuousOn w I) :
    ContinuousOn (fun t => chartB G (p t) (w t) (V (p t))) I := by
  intro t ht
  exact C.pair_tendsto (hO ht) (hp t ht)
    (Filter.mem_of_superset self_mem_nhdsWithin (fun _ h => hO h)) (hw t ht)

namespace ActualNormalBox
variable {z : SpaceTimeModel} {A : ActualChartIVP G O z} (B : ActualNormalBox A)
    {y : SpaceTimeModel}

/-- A family of arbitrarily nearby earlier centres. Its logarithm at
the old point starts in the strict future cone of that very centre. -/
theorem earlier_centres (C : ChartCone G O V) (hx : x ∈ Metric.ball z B.r) :
    ∃ p : ℝ → SpaceTimeModel, Tendsto p (𝓝[>] 0) (𝓝 x) ∧
      ∀ᶠ s in 𝓝[>] 0, p s ∈ Metric.ball z B.r ∧ ChartTimelike G V (p s) (B.log (p s) x) := by
  obtain ⟨w,hw,hwf⟩ := C.small_time (B.point_mem hx) B.δ_pos
  let p := fun s : ℝ => x + s • (-w)
  have hc : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : p 0 = x := by simp [p]
  have hp : Tendsto p (𝓝[>] 0) (𝓝 x) := h0 ▸ hc.continuousWithinAt
  have hball : ∀ᶠ s in 𝓝[>] 0, p s ∈ Metric.ball z B.r :=
    hp.eventually (Metric.isOpen_ball.eventually_mem hx)
  have ho : ∀ᶠ s in 𝓝[>] 0, p s ∈ O := hball.mono (fun _ h => B.point_mem h)
  have hu := C.timelike_eventually (B.point_mem hx) hp ho (B.shifted_log_limit C.spray hx hw) hwf
  refine ⟨p,hp,?_⟩
  filter_upwards [hball,hu,self_mem_nhdsWithin] with s hs hu' hpos
  have h := hu'.scale (show (0:ℝ) < s from hpos)
  rw [smul_inv_smul₀ (show (0:ℝ) < s from hpos).ne'] at h
  exact ⟨hs,h⟩

/-- One time orientation for the entire real geodesic, whether
specified at time zero or time one. -/
theorem timelike_along (C : ChartCone G O V) (hx : x ∈ Metric.ball z B.r)
    (hv : ‖v‖ < B.δ) (hneg : chartB G x v v < 0) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (htime : chartB G (A.unitArc (x,v) s).1 (A.unitArc (x,v) s).2
      (V (A.unitArc (x,v) s).1) < 0) :
    ∀ t ∈ Icc (0:ℝ) 1, ChartTimelike G V (A.unitArc (x,v) t).1 (A.unitArc (x,v) t).2 := by
  let c := A.unitArc (x,v)
  let p := fun t => (c t).1
  let w := fun t => (c t).2
  let H := fun t => chartB G (p t) (w t) (V (p t))
  have hsub : Icc (0:ℝ) 1 ⊆ Icc (-1:ℝ) 1 := Icc_subset_Icc (by norm_num) le_rfl
  have hc := A.unitArc_true (B.src x hx v hv).2
  have hO : MapsTo p (Icc (0:ℝ) 1) O := fun _ ht => (hc _ (hsub ht)).1
  have hcc : ContinuousOn c (Icc (0:ℝ) 1) :=
    fun _ ht => (hc _ (hsub ht)).2.continuousAt.continuousWithinAt
  have hh : ContinuousOn H (Icc (0:ℝ) 1) := C.time_trace hcc.fst hO hcc.snd
  have hq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : chartB G (p t) (w t) (w t) < 0 :=
    lt_of_eq_of_lt (B.energy_at C.metric hx hv ht) hneg
  have hne (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : H t ≠ 0 := by
    have hn : w t ≠ 0 := fun he => by
      have h := hq t ht
      rw [he,map_zero] at h
      exact lt_irrefl _ h
    exact C.pair_ne_zero (hO ht) hn (hq t ht).le (C.time _ (hO ht))
  exact fun t ht => ⟨hq t ht,actual_interval_sign hh hne hs htime t ht⟩

theorem timelike_tip_iff (C : ChartCone G O V) (hx : x ∈ Metric.ball z B.r)
    (hy : y ∈ Metric.ball z B.r) :
    ChartTimelike G V y (B.tip x y) ↔ ChartTimelike G V x (B.log x y) := by
  have hs := (B.velocity_small hx hy).trans (half_lt_self B.δ_pos)
  have he : (A.unitArc (x,B.log x y) 1).1 = y := (B.geodesic_to hx hy).2.1
  constructor
  · intro h
    have hneg : chartB G x (B.log x y) (B.log x y) < 0 :=
      lt_of_eq_of_lt (B.tip_square C.metric hx hy).symm h.1
    have h1 := B.timelike_along C hx hs hneg (s:=1) (by norm_num)
      (by rw [he];exact h.2) 0 (by norm_num)
    rw [A.unitArc_zero] at h1
    exact h1
  · intro h
    have h0 := B.timelike_along C hx hs h.1 (s:=0) (by norm_num)
      (by rw [A.unitArc_zero];exact h.2) 1 (by norm_num)
    rw [he] at h0
    exact h0

end ActualNormalBox
end
end EMClassification
#print axioms EMClassification.trueGeodesicArc_unique_back
#print axioms EMClassification.TrueGeodesicArc.velocity_ne_zero
#print axioms EMClassification.ActualChartIVP.unitArc_nonstop
#print axioms EMClassification.ChartTimelike.scale
#print axioms EMClassification.ChartCone.small_time
#print axioms EMClassification.ChartCone.pair_tendsto
#print axioms EMClassification.ChartCone.timelike_eventually
#print axioms EMClassification.ChartCone.time_trace
#print axioms EMClassification.ActualNormalBox.earlier_centres
#print axioms EMClassification.ActualNormalBox.timelike_along
#print axioms EMClassification.ActualNormalBox.timelike_tip_iff
