import RAY_ACTUAL_RETREAT_R3
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Connected.Clopen

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification

theorem ConnectionMap.spray {G F : Cov2} {f : SpaceTimeModel → SpaceTimeModel} {z : GeodesicState}
    (h : ConnectionMap G F f z.1) :
    stateMapJet f z (geodesicField G z) = geodesicField F (stateMap f z) := by
  rcases z with ⟨x,k⟩
  refine Prod.ext rfl ?_
  change fderiv ℝ (fderiv ℝ f) x k k + fderiv ℝ f x (geodesicField G (x,k)).2 =
    (geodesicField F (f x,fderiv ℝ f x k)).2
  change ConnectionMap G F f x at h
  rw [chartGamma_geodesic,chartGamma_geodesic,map_neg,← h k k]
  abel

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

noncomputable section
variable (H : ClassificationInput (M:=M) (S:=S))

structure GeoAt (c : ℝ → M × SpaceTimeModel) (t : ℝ) : Prop where
  cont : ContinuousAt (Prod.fst ∘ c) t
  read : ∀ p : M, (c t).1 ∈ (extChartAt STModel p).source →
    HasDerivAt (phaseIn p ∘ c) (geodesicField (coordTensor H.g p) (phaseIn p (c t))) t

def Flight (s : ℝ) (u v : M × SpaceTimeModel) : Prop :=
  0 ≤ s ∧ ∃ c : ℝ → M × SpaceTimeModel, c 0 = u ∧ c s = v ∧ ∀ t ∈ Icc (0:ℝ) s, H.GeoAt c t

variable {H} {p : M} {c d : ℝ → M × SpaceTimeModel} {s t a b : ℝ}

theorem geoAt_of_chart (ht : ContinuousAt (Prod.fst ∘ c) t)
    (hp : (c t).1 ∈ (extChartAt STModel p).source)
    (hd : HasDerivAt (phaseIn p ∘ c) (geodesicField (coordTensor H.g p) (phaseIn p (c t))) t) :
    H.GeoAt c t := by
  refine ⟨ht,fun q hq => ?_⟩
  let f := H.rechart p q
  let u := phaseIn p (c t)
  have he : stateMap f u = phaseIn q (c t) := H.rechart_state hp hq
  have hf : ContDiffAt ℝ (1+1) f u.1 := (H.rechart_iso hp hq).smooth
  rw [← he,← (H.rechart_connection hp hq).spray (z:=u)]
  apply (stateMap_jet hf hd rfl).congr_of_eventuallyEq
  filter_upwards [ht.eventually ((isOpen_extChartAt_source p).eventually_mem hp),
      ht.eventually ((isOpen_extChartAt_source q).eventually_mem hq)] with r hr hr'
  exact (H.rechart_state (z:=c r) hr hr').symm

theorem geoAt_out {u : ℝ → GeodesicState}
    (hp : (u t).1 ∈ (extChartAt STModel p).target)
    (hd : HasDerivAt u (geodesicField (coordTensor H.g p) (u t)) t) :
    H.GeoAt (phaseOut p ∘ u) t := by
  have hh : ((phaseOut p ∘ u) t).1 ∈ (extChartAt STModel p).source :=
    (extChartAt STModel p).map_target hp
  apply geoAt_of_chart _ hh
  · rw [comp_apply,phaseIn_out _ hp]
    apply hd.congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.fst.eventually ((isOpen_extChartAt_target p).eventually_mem hp)]
      with s hs
    exact phaseIn_out p hs
  exact ((continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds hp)).comp
    (f:=Prod.fst ∘ u) hd.continuousAt.fst

theorem GeoAt.congr (h : H.GeoAt c t) (he : d =ᶠ[𝓝 t] c) : H.GeoAt d t := by
  refine ⟨h.cont.congr (he.symm.fun_comp _),fun p hp => ?_⟩
  rw [he.eq_of_nhds] at hp ⊢
  exact (h.read p hp).congr_of_eventuallyEq (he.fun_comp _)

theorem GeoAt.shift (h : H.GeoAt c (t+a)) :
    H.GeoAt (fun s => c (s+a)) t := by
  refine ⟨?_,fun p hp => (h.read p hp).comp_add_const t a⟩
  exact h.cont.comp (f:=fun s : ℝ => s+a) (continuousAt_id.add continuousAt_const)

theorem GeoAt.join (hc : H.GeoAt c t) (hd : H.GeoAt d t) (he : c t = d t) :
    H.GeoAt (fun s => if s ≤ t then c s else d s) t := by
  let f := fun s => if s ≤ t then c s else d s
  have h₀ : f t = c t := ite_eq_left le_rfl
  have h₁ : EqOn f c (Iic t) := fun _ h => ite_eq_left h
  have h₂ : EqOn f d (Ici t) := by
    intro x hx
    change t ≤ x at hx
    rcases eq_or_lt_of_le hx with h | h
    · subst x; exact h₀.trans he
    exact ite_eq_right (not_le.mpr h)
  refine ⟨?_,fun p hp => ?_⟩
  swap
  · change HasDerivAt (phaseIn p ∘ f) (geodesicField _ (phaseIn p (f t))) t
    change (f t).1 ∈ _ at hp
    rw [h₀] at hp ⊢
    have hL := hc.read p hp
    have hR := hd.read p (he ▸ hp)
    rw [← he] at hR
    have hl := hL.hasDerivWithinAt.congr (s:=Iic t) (f₁:=phaseIn p ∘ f)
      (fun _ hx => congrArg _ (h₁ hx)) (congrArg _ h₀)
    have hr := hR.hasDerivWithinAt.congr (s:=Ici t) (f₁:=phaseIn p ∘ f)
      (fun _ hx => congrArg _ (h₂ hx)) (congrArg _ (h₀.trans he))
    have h := hl.union hr
    rw [Iic_union_Ici,hasDerivWithinAt_univ] at h
    exact h
  have hl : ContinuousWithinAt (Prod.fst ∘ f) (Iic t) t :=
    hc.cont.continuousWithinAt.congr (fun _ hx => congrArg _ (h₁ hx)) (congrArg _ h₀)
  have hr : ContinuousWithinAt (Prod.fst ∘ f) (Ici t) t :=
    hd.cont.continuousWithinAt.congr (fun _ hx => congrArg _ (h₂ hx)) (congrArg _ (h₀.trans he))
  have h := hl.union hr
  rwa [Iic_union_Ici,continuousWithinAt_univ] at h

end
end ClassificationInput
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

noncomputable section
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}
    {c d : ℝ → M × SpaceTimeModel} {s t a b : ℝ} {u v w : M × SpaceTimeModel}

theorem Flight.comp (h : H.Flight s u v) (g : H.Flight t v w) :
    H.Flight (s+t) u w := by
  obtain ⟨hs,c,ha,hb,hc⟩ := h
  obtain ⟨ht,d,ha',hb',hd⟩ := g
  let q := fun r => d (r + -s)
  have he : c s = q s := by rw [hb,show q s = d 0 by unfold q;rw [add_neg_cancel],ha']
  have hq (r : ℝ) (hr : r ∈ Icc s (s+t)) : H.GeoAt q r :=
    GeoAt.shift (hd _ ⟨by linarith [hr.1],by linarith [hr.2]⟩)
  let f := fun r => if r ≤ s then c r else q r
  have hL (r) (hr : r ≤ s) : f r = c r := ite_eq_left hr
  have hR (r) (hr : s ≤ r) : f r = q r := by
    rcases eq_or_lt_of_le hr with h | h
    · subst r;exact (hL s le_rfl).trans he
    exact ite_eq_right (not_le.mpr h)
  refine ⟨add_nonneg hs ht,f,(hL 0 hs).trans ha,?_,?_⟩
  · rw [hR _ (le_add_of_nonneg_right ht)]
    unfold q
    rw [show s+t + -s = t by ring,hb']
  intro r hr
  rcases lt_trichotomy r s with h|h|h
  · apply (hc r ⟨hr.1,h.le⟩).congr
    filter_upwards [gt_mem_nhds h] with a ha
    exact hL a (le_of_lt ha)
  · subst r
    exact (hc s (right_mem_Icc.mpr hs)).join (hq s ⟨le_rfl,le_add_of_nonneg_right ht⟩) he
  apply (hq r ⟨h.le,hr.2⟩).congr
  filter_upwards [lt_mem_nhds h] with a ha
  exact hR a (le_of_lt ha)

theorem Flight.split (h : H.Flight s u v) (ht : t ∈ Icc 0 s) :
    ∃ w, H.Flight t u w ∧ H.Flight (s-t) w v := by
  obtain ⟨_,c,ha,hb,hc⟩ := h
  refine ⟨c t,⟨ht.1,c,ha,rfl,fun r hr => hc r ⟨hr.1,hr.2.trans ht.2⟩⟩,
    sub_nonneg.mpr ht.2,fun r => c (r+t),by change c (0+t) = c t; rw [zero_add],by change c ((s-t)+t) = v; rw [sub_add_cancel];exact hb,?_⟩
  intro r hr
  exact GeoAt.shift (hc _ ⟨add_nonneg hr.1 ht.1,by linarith [hr.2]⟩)

theorem Flight.zero (h : H.Flight 0 u v) : u = v := by
  obtain ⟨_,_,ha,hb,_⟩ := h
  exact ha.symm.trans hb

end
end ClassificationInput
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

noncomputable section
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}
    {c d : ℝ → M × SpaceTimeModel} {s t a b : ℝ} {u v w : M × SpaceTimeModel}

theorem geo_read (hc : ∀ t ∈ Icc a b, H.GeoAt c t)
    (hp : ∀ t ∈ Icc a b, (c t).1 ∈ (extChartAt STModel p).source) :
    TrueGeodesicArc (coordTensor H.g p) (extChartAt STModel p).target
      (phaseIn p ∘ c) (Icc a b) :=
  fun t ht => ⟨(extChartAt STModel p).map_source (hp t ht),(hc t ht).read p (hp t ht)⟩

theorem geo_local_iff (hab : a ≤ b) (hc : ∀ t ∈ Icc a b, H.GeoAt c t)
    (hd : ∀ t ∈ Icc a b, H.GeoAt d t)
    (hp : ∀ t ∈ Icc a b, (c t).1 ∈ (extChartAt STModel p).source ∧
      (d t).1 ∈ (extChartAt STModel p).source) :
    c a = d a ↔ c b = d b := by
  have h₁ := geo_read (p:=p) hc fun t ht => (hp t ht).1
  have h₂ := geo_read (p:=p) hd fun t ht => (hp t ht).2
  have hg := actualWritten_regularSpray H.g H.g_smooth H.lorentz p (Subset.refl _)
  have h3 (t) (ht : t ∈ Icc a b) (he : (phaseIn p ∘ c) t = (phaseIn p ∘ d) t) : c t = d t :=
    (phaseOut_in p (z:=c t) (hp t ht).1).symm.trans
      ((congrArg (phaseOut p) he).trans (phaseOut_in p (z:=d t) (hp t ht).2))
  constructor
  · intro ha
    exact h3 b (right_mem_Icc.mpr hab) (trueGeodesicArc_unique hg h₁ h₂
      (congrArg (phaseIn p) ha) (right_mem_Icc.mpr hab))
  intro hb
  exact h3 a (left_mem_Icc.mpr hab) (trueGeodesicArc_unique_back hg h₁ h₂
    (congrArg (phaseIn p) hb) (left_mem_Icc.mpr hab))

theorem geo_uniq_near (hc : ∀ t ∈ Icc a b, H.GeoAt c t)
    (hd : ∀ t ∈ Icc a b, H.GeoAt d t) (ht : t ∈ Icc a b) :
    ∀ᶠ s in 𝓝[Icc a b] t, c t = d t ↔ c s = d s := by
  let _ : T2Space M := H.hausdorff
  have h₁ := (hc t ht).cont
  have h₂ := (hd t ht).cont
  by_cases he : (c t).1 = (d t).1
  · let p := (c t).1
    let A := (extChartAt STModel p).source
    have ho : IsOpen A := isOpen_extChartAt_source p
    have hp : (c t).1 ∈ A := mem_extChartAt_source p
    have hq : (d t).1 ∈ A := he ▸ hp
    have hx : ∀ᶠ r in 𝓝 t, (c r).1 ∈ A ∧ (d r).1 ∈ A :=
      (h₁.eventually (ho.eventually_mem hp)).and (h₂.eventually (ho.eventually_mem hq))
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hx
    rw [Real.ball_eq_Ioo] at hsub
    have ht' : t ∈ Ioo (t-ε) (t+ε) := ⟨by linarith,by linarith⟩
    have loc {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
        (hu' : u ∈ Ioo (t-ε) (t+ε)) (hv' : v ∈ Ioo (t-ε) (t+ε)) (huv : u ≤ v) :
        c u = d u ↔ c v = d v :=
      geo_local_iff (H:=H) (p:=p) huv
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
    (by change (c s).1 ∈ V; rw [h];exact hs')
  exact iff_of_false (fun h => he (congrArg Prod.fst h)) hn

theorem geo_unique (hc : ∀ t ∈ Icc a b, H.GeoAt c t)
    (hd : ∀ t ∈ Icc a b, H.GeoAt d t) (ht : t ∈ Icc a b) (he : c t = d t) :
    EqOn c d (Icc a b) := by
  intro s hs
  have h := isPreconnected_Icc.induction₂ (fun u v => c u = d u ↔ c v = d v)
    (fun _ hu => geo_uniq_near hc hd hu)
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) ht hs
  exact h.mp he

theorem Flight.right (h : H.Flight s u v) (g : H.Flight s u w) : v = w := by
  obtain ⟨hs,c,ha,hb,hc⟩ := h
  obtain ⟨_,d,ha',hb',hd⟩ := g
  exact hb.symm.trans ((geo_unique hc hd (left_mem_Icc.mpr hs) (ha.trans ha'.symm)
    (right_mem_Icc.mpr hs)).trans hb')

theorem Flight.left (h : H.Flight s u w) (g : H.Flight s v w) : u = v := by
  obtain ⟨hs,c,ha,hb,hc⟩ := h
  obtain ⟨_,d,ha',hb',hd⟩ := g
  exact ha.symm.trans ((geo_unique hc hd (right_mem_Icc.mpr hs) (hb.trans hb'.symm)
    (left_mem_Icc.mpr hs)).trans ha')

end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ConnectionMap.spray
#print axioms EMClassification.ClassificationInput.geoAt_of_chart
#print axioms EMClassification.ClassificationInput.geoAt_out
#print axioms EMClassification.ClassificationInput.GeoAt.congr
#print axioms EMClassification.ClassificationInput.GeoAt.shift
#print axioms EMClassification.ClassificationInput.GeoAt.join
#print axioms EMClassification.ClassificationInput.Flight.comp
#print axioms EMClassification.ClassificationInput.Flight.split
#print axioms EMClassification.ClassificationInput.Flight.zero
#print axioms EMClassification.ClassificationInput.geo_read
#print axioms EMClassification.ClassificationInput.geo_local_iff
#print axioms EMClassification.ClassificationInput.geo_uniq_near
#print axioms EMClassification.ClassificationInput.geo_unique
#print axioms EMClassification.ClassificationInput.Flight.right
#print axioms EMClassification.ClassificationInput.Flight.left
