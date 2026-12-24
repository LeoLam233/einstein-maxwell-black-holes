import RAY_ACTUAL_LINEAR_SPRAY

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {G H : Cov2} {x : SpaceTimeModel} {f : SpaceTimeModel → SpaceTimeModel}

def ConnectionMap (G H : Cov2) (f : SpaceTimeModel → SpaceTimeModel) (x : SpaceTimeModel) : Prop :=
  ∀ u v, fderiv ℝ (fderiv ℝ f) x u v +
    chartGamma H (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) =
    fderiv ℝ f x (chartGamma G x u v)

theorem connection_of_diagonal (hf : ContDiffAt ℝ (1+1) f x)
    (hg : MetricConnectionAt G x) (hh : MetricConnectionAt H (f x))
    (h : ∀ v, immersionA H f x v = fderiv ℝ f x (chartGamma G x v v)) :
    ConnectionMap G H f x := by
  intro u v
  have hs := hf.isSymmSndFDerivAt (by simp;decide) v u
  have h1 := h u
  have h2 := h v
  have h3 := h (u+v)
  simp only [immersionA,chartGamma_geodesic,sub_neg_eq_add,map_add,add_apply,hs,
    hg.torsion v u,hh.torsion (fderiv ℝ f x v) (fderiv ℝ f x u)] at h1 h2 h3
  have hdouble {a b : SpaceTimeModel} (he : a + a = b + b) : a = b := by
    apply (smul_right_injective SpaceTimeModel (by norm_num : (2:ℝ) ≠ 0))
    change (2:ℝ) • a = (2:ℝ) • b
    rw [two_smul,two_smul]
    exact he
  apply hdouble
  rw [← h1,← h2] at h3
  let a := fderiv ℝ (fderiv ℝ f) x u u + chartGamma H (f x) (fderiv ℝ f x u) (fderiv ℝ f x u)
  let b := fderiv ℝ (fderiv ℝ f) x v v + chartGamma H (f x) (fderiv ℝ f x v) (fderiv ℝ f x v)
  generalize hD : fderiv ℝ (fderiv ℝ f) x u v = d at h3 ⊢
  generalize hC : chartGamma H (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) = c at h3 ⊢
  generalize hF : fderiv ℝ f x (chartGamma G x u v) = g at h3 ⊢
  have hs' : (a+b) + ((d+c)+(d+c)) = (a+b) + (g+g) := by
    unfold a b
    apply sub_eq_zero.mp
    have h0 := sub_eq_zero.mpr h3
    exact Eq.trans (by abel) h0
  exact add_left_cancel hs'

def stateMap (f : SpaceTimeModel → SpaceTimeModel) (z : GeodesicState) : GeodesicState :=
  (f z.1,fderiv ℝ f z.1 z.2)

def stateMapJet (f : SpaceTimeModel → SpaceTimeModel) (z w : GeodesicState) : GeodesicState :=
  (fderiv ℝ f z.1 w.1,fderiv ℝ (fderiv ℝ f) z.1 w.1 z.2 + fderiv ℝ f z.1 w.2)

theorem stateMap_jet {z w : GeodesicState} {c : ℝ → GeodesicState} {t : ℝ}
    (hf : ContDiffAt ℝ (1+1) f z.1) (hc : HasDerivAt c w t) (hz : c t = z) :
    HasDerivAt (stateMap f ∘ c) (stateMapJet f z w) t := by
  have hx : HasDerivAt (fun s => (c s).1) w.1 t :=
    (ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel).hasFDerivAt.comp_hasDerivAt _ hc
  have hk : HasDerivAt (fun s => (c s).2) w.2 t :=
    (ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel).hasFDerivAt.comp_hasDerivAt _ hc
  have hq := (hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
    t hx (congrArg Prod.fst hz.symm)
  have hp := ((hf.fderiv_right_succ.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
    t hx (congrArg Prod.fst hz.symm)).clm_apply hk
  dsimp only [comp_apply] at hp
  rw [hz] at hp
  exact hq.prodMk hp

theorem ConnectionMap.covariant {z : GeodesicState} (h : ConnectionMap G H f z.1)
    (hg : MetricConnectionAt G z.1) (hh : MetricConnectionAt H (f z.1)) (w : GeodesicState) :
    covVariation H (stateMap f z) (stateMapJet f z w) =
      fderiv ℝ f z.1 (covVariation G z w) := by
  simp only [covVariation,stateMap,stateMapJet,map_add]
  rw [hg.torsion z.2 w.1,hh.torsion (fderiv ℝ f z.1 z.2) _,← h w.1 z.2]
  abel

end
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
variable (H : ClassificationInput (M:=M) (S:=S)) {p q y : M}

def rechart (p q : M) := H.stationWrite 0 p q

theorem rechart_val (hp : y ∈ (extChartAt STModel p).source) (q : M) :
    H.rechart p q (extChartAt STModel p y) = extChartAt STModel q y := by
  unfold rechart stationWrite
  simp only [comp_apply,(extChartAt STModel p).left_inv hp,H.flow.zero]

theorem rechart_iso (hp : y ∈ (extChartAt STModel p).source)
    (hq : y ∈ (extChartAt STModel q).source) :
    WrittenIsometryAt (coordTensor H.g p) (coordTensor H.g q)
      (H.rechart p q) (extChartAt STModel p y) := by
  apply H.stationWrite_isometry 0 p q ((extChartAt STModel p).map_source hp)
  rw [(extChartAt STModel p).left_inv hp,H.flow.zero]
  exact hq

theorem rechart_deriv (hp : y ∈ (extChartAt STModel p).source)
    (hq : y ∈ (extChartAt STModel q).source) (v : SpaceTimeModel) :
    fderiv ℝ (H.rechart p q) (extChartAt STModel p y) (chartForward p y v) = chartForward q y v := by
  let z := extChartAt STModel p y
  let u : SpaceTimeModel := chartForward p y v
  have hv : H.flow.eval 0 ((extChartAt STModel p).symm z) ∈ (extChartAt STModel q).source := by
    unfold z
    rw [(extChartAt STModel p).left_inv hp,H.flow.zero]
    exact hq
  have he := H.stationWrite_derivative 0 p q ((extChartAt STModel p).map_source hp) hv u
  let A (x : M) (w : SpaceTimeModel) :=
    chartForward q (H.flow.eval 0 x) (H.framePush 0 x w)
  have hB : A y v = chartForward q y v := by
    have h : (fun w : SpaceTimeModel => chartForward q (H.flow.eval 0 y) w) (H.framePush 0 y v) =
        chartForward q y v := by
      rw [H.framePush_zero,H.flow.zero]
    exact h
  exact he.trans ((congrArg₂ A ((extChartAt STModel p).left_inv hp) (chartBackward_forward p y hp v)).trans hB)

theorem rechart_connection (hp : y ∈ (extChartAt STModel p).source)
    (hq : y ∈ (extChartAt STModel q).source) :
    ConnectionMap (coordTensor H.g p) (coordTensor H.g q) (H.rechart p q) (extChartAt STModel p y) := by
  let f := H.rechart p q
  let z := extChartAt STModel p y
  let G := coordTensor H.g p
  let F := coordTensor H.g q
  have hx : z ∈ (extChartAt STModel p).target := (extChartAt STModel p).map_source hp
  have hy : f z ∈ (extChartAt STModel q).target := by
    rw [show f z = extChartAt STModel q y from H.rechart_val hp q]
    exact (extChartAt STModel q).map_source hq
  have h := H.rechart_iso hp hq
  obtain ⟨hg,hd,_⟩ := actualRegularWrittenMetric H.g H.g_smooth H.lorentz p (Subset.refl _) _ hx
  obtain ⟨hh,he,hs⟩ := actualRegularWrittenMetric H.g H.g_smooth H.lorentz q (Subset.refl _) _ hy
  apply connection_of_diagonal h.smooth (actualMetricConnectionAt H.g H.g_smooth H.lorentz p _ hx)
    (actualMetricConnectionAt H.g H.g_smooth H.lorentz q _ hy)
  intro v
  apply H.chartNondegenerate q hq
  intro u
  have hm := h.spray_pair hg hd hh he hs (chartForward p y u) v
  have ht := h.pair (chartForward p y u) (chartGamma G z v v)
  rw [chartGamma_geodesic,map_neg,neg_neg] at hm
  have hc := hm.trans ht.symm
  change chartB F (f z) (fderiv ℝ f z (chartForward p y u)) (immersionA F f z v) =
    chartB F (f z) (fderiv ℝ f z (chartForward p y u)) (fderiv ℝ f z (chartGamma G z v v)) at hc
  rw [show f z = extChartAt STModel q y from H.rechart_val hp q,
    show fderiv ℝ f z (chartForward p y u) = chartForward q y u from H.rechart_deriv hp hq u] at hc
  exact hc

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
variable (H : ClassificationInput (M:=M) (S:=S))

def phaseIn (p : M) (z : M × SpaceTimeModel) : GeodesicState :=
  (extChartAt STModel p z.1,chartForward p z.1 z.2)

def phaseOut (p : M) (z : GeodesicState) : M × SpaceTimeModel :=
  ((extChartAt STModel p).symm z.1,mfderiv STModel STModel (extChartAt STModel p).symm z.1 z.2)

theorem phaseOut_in (p : M) {z : M × SpaceTimeModel} (hz : z.1 ∈ (extChartAt STModel p).source) :
    phaseOut p (phaseIn p z) = z :=
  Prod.ext ((extChartAt STModel p).left_inv hz) (chartBackward_forward p z.1 hz z.2)

theorem phaseIn_out (p : M) {z : GeodesicState} (hz : z.1 ∈ (extChartAt STModel p).target) :
    phaseIn p (phaseOut p z) = z := by
  refine Prod.ext ((extChartAt STModel p).right_inv hz) ?_
  let y := (extChartAt STModel p).symm z.1
  have hy := (extChartAt STModel p).map_target hz
  have he : extChartAt STModel p y = z.1 := (extChartAt STModel p).right_inv hz
  have hw : (phaseOut p z).2 = chartBackward p y z.2 := by
    unfold chartBackward
    dsimp only
    rw [he]
    rfl
  exact (congrArg (chartForward p y) hw).trans (chartForward_backward p y hy z.2)

theorem rechart_state {p q : M} {z : M × SpaceTimeModel}
    (hp : z.1 ∈ (extChartAt STModel p).source) (hq : z.1 ∈ (extChartAt STModel q).source) :
    stateMap (H.rechart p q) (phaseIn p z) = phaseIn q z :=
  Prod.ext (H.rechart_val hp q) (H.rechart_deriv hp hq z.2)

structure PhaseJet (z : M × SpaceTimeModel) (J P : SpaceTimeModel) (c : ℝ → M × SpaceTimeModel) : Prop where
  val : c 0 = z
  cont : ContinuousAt (Prod.fst ∘ c) 0
  read : ∀ p : M, z.1 ∈ (extChartAt STModel p).source →
    ∃ w, HasDerivAt (phaseIn p ∘ c) w 0 ∧ w.1 = chartForward p z.1 J ∧
      covVariation (coordTensor H.g p) (phaseIn p z) w = chartForward p z.1 P

variable {H} {p q : M} {z : M × SpaceTimeModel} {c : ℝ → M × SpaceTimeModel}
    {J P : SpaceTimeModel} {w : GeodesicState}

theorem phaseJet_of_chart (hc : c 0 = z) (ht : ContinuousAt (Prod.fst ∘ c) 0)
    (hp : z.1 ∈ (extChartAt STModel p).source) (hd : HasDerivAt (phaseIn p ∘ c) w 0)
    (hJ : w.1 = chartForward p z.1 J)
    (hP : covVariation (coordTensor H.g p) (phaseIn p z) w = chartForward p z.1 P) :
    H.PhaseJet z J P c := by
  refine ⟨hc,ht,fun q hq => ?_⟩
  let f := H.rechart p q
  let u := phaseIn p z
  have hu : (phaseIn p ∘ c) 0 = u := congrArg (phaseIn p) hc
  have he : stateMap f u = phaseIn q z := H.rechart_state hp hq
  have hf : ContDiffAt ℝ (1+1) f u.1 := (H.rechart_iso hp hq).smooth
  have hg : MetricConnectionAt (coordTensor H.g p) u.1 :=
    actualMetricConnectionAt H.g H.g_smooth H.lorentz p _ ((extChartAt STModel p).map_source hp)
  have hh : MetricConnectionAt (coordTensor H.g q) (f u.1) := by
    rw [show f u.1 = extChartAt STModel q z.1 from H.rechart_val hp q]
    exact actualMetricConnectionAt H.g H.g_smooth H.lorentz q _ ((extChartAt STModel q).map_source hq)
  refine ⟨stateMapJet f u w,?_,?_,?_⟩
  · apply (stateMap_jet hf hd hu).congr_of_eventuallyEq
    have ht' : Tendsto (Prod.fst ∘ c) (𝓝 0) (𝓝 z.1) := (congrArg Prod.fst hc) ▸ ht.tendsto
    filter_upwards [ht'.eventually ((isOpen_extChartAt_source p).eventually_mem hp),
      ht'.eventually ((isOpen_extChartAt_source q).eventually_mem hq)] with r hr hr'
    exact (H.rechart_state (z:=c r) hr hr').symm
  · change fderiv ℝ f u.1 w.1 = _
    rw [hJ]
    exact H.rechart_deriv hp hq J
  rw [← he,(H.rechart_connection hp hq).covariant (z:=u) hg hh w]
  exact (congrArg (fderiv ℝ f u.1) hP).trans (H.rechart_deriv hp hq P)

end
end ClassificationInput
end EMClassification
#print axioms EMClassification.connection_of_diagonal
#print axioms EMClassification.stateMap_jet
#print axioms EMClassification.ConnectionMap.covariant
#print axioms EMClassification.ClassificationInput.rechart_val
#print axioms EMClassification.ClassificationInput.rechart_iso
#print axioms EMClassification.ClassificationInput.rechart_deriv
#print axioms EMClassification.ClassificationInput.rechart_connection
#print axioms EMClassification.ClassificationInput.phaseOut_in
#print axioms EMClassification.ClassificationInput.phaseIn_out
#print axioms EMClassification.ClassificationInput.rechart_state
#print axioms EMClassification.ClassificationInput.phaseJet_of_chart
