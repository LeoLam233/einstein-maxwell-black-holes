import RAY_ACTUAL_SHOT_CORE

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
namespace ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y z : actualPathClassCover x0} {R : ℝ} {hR : H.R < R} (E : H.ActualSphereRay x0 hR)

open scoped ContDiff

def launchK (p : M) (r : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :=
  r • H.helm p (E.time,R • c s) (c s)

structure LabelJet (c : ℝ → EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) : Prop where
  zero : c 0 = E.final.val
  diff : HasDerivAt c v 0
  unit : ∀ᶠ s in 𝓝 (0:ℝ), c s ∈ Metric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1
  perp : inner ℝ E.final.val v = 0

variable {E} {p : M} {r : ℝ} {c : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)} {k : SpaceTimeModel}

theorem LabelJet.tends (h : E.LabelJet c v) :
    Tendsto (fun s => H.tailSweep (E.time,R • c s)) (𝓝 (0:ℝ)) (𝓝 (H.coverPoint x0 E.finish)) := by
  have ht : Tendsto (fun s => (E.time,R • c s)) (𝓝 (0:ℝ)) (𝓝 (E.time,R • E.final.val)) :=
    by rw [← h.zero]; exact tendsto_const_nhds.prodMk_nhds (h.diff.const_smul R).continuousAt.tendsto
  have hu := hR.trans_eq (H.actualSphereRadius_eq hR E.final).symm
  rw [E.finish_read]
  exact (H.tailSweep_smooth hu).continuousAt.tendsto.comp ht

theorem LabelJet.launch_deriv (h : E.LabelJet c v) (hs : H.GoodSphere R)
    (hp : H.coverPoint x0 E.finish ∈ (extChartAt STModel p).source) (r : ℝ) :
    ∃ d, HasDerivAt (E.launchK p r c) d 0 := by
  rw [E.finish_read] at hp
  have hh := (hs.helm_smooth E.final hp).differentiableAt (by simp)
  exact ⟨_,(hh.hasFDerivAt.comp_hasDerivAt_of_eq 0 h.diff h.zero.symm).const_smul r⟩

theorem LabelJet.launch_eq (h : E.LabelJet c v) (hs : H.GoodSphere R)
    (hp : H.coverPoint x0 E.finish ∈ (extChartAt STModel p).source) (hk : k = r • E.endTangent) :
    E.launchK p r c 0 = E.writeAt p k := by
  have h₀ : E.launch r (c 0) = (H.coverPoint x0 E.finish,k) := by
    rw [h.zero,launch,E.end_state,hk]; rfl
  rw [E.finish_read] at hp
  have he := E.launch_read hs E.final hp r
  rw [← h.zero] at he
  exact congrArg Prod.snd (he.symm.trans (congrArg (phaseIn p) h₀))

def LaunchGood (E : H.ActualSphereRay x0 hR) (p : M) (r : ℝ) (a : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ‖R • a‖ = R ∧
    phaseIn p (E.launch r a) = (E.readMap p (R • a),r • H.helm p (E.time,R • a) a) ∧
    chartB (coordTensor H.g p) (E.readMap p (R • a))
      (r • H.helm p (E.time,R • a) a) (r • H.helm p (E.time,R • a) a) = 0 ∧
    ∀ u : SpaceModel, inner ℝ (R • a) u = 0 → chartB (coordTensor H.g p) (E.readMap p (R • a))
      (r • H.helm p (E.time,R • a) a) (fderiv ℝ (E.readMap p) (R • a) u) = 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 450000 in
theorem launch_good (E : H.ActualSphereRay x0 hR) (hs : H.GoodSphere R)
    (a : ActualEndUnitSphere) (hp : H.tailSweep (E.time,R • a.val) ∈ (extChartAt STModel p).source)
    (r : ℝ) : E.LaunchGood p r a.val := by
  unfold LaunchGood
  refine ⟨H.actualSphereRadius_eq hR a,E.launch_read (p:=p) hs a hp r, ?_, ?_⟩
  · exact E.null_read (p:=p) hs a hp r
  · intro u hu
    exact E.normal_read (p:=p) hs a hp r (w:=u) hu

theorem LabelJet.launch_properties (h : E.LabelJet c v) (hs : H.GoodSphere R)
    (hp : H.coverPoint x0 E.finish ∈ (extChartAt STModel p).source) (r : ℝ) :
    ∀ᶠ s in 𝓝 (0:ℝ), E.LaunchGood p r (c s) := by
  filter_upwards [h.unit,E.launch_src hp h.diff h.zero] with s ha hq
  exact E.launch_good hs ⟨c s,ha⟩ hq r

theorem LabelJet.read_jet (h : E.LabelJet c v)
    (hp : H.coverPoint x0 E.finish ∈ (extChartAt STModel p).source) :
    HasDerivAt (fun s => E.readMap p (R • c s)) (E.writeAt p (E.spatial (R • v))) 0 := by
  have hh := ((E.map_smooth hp).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (h.diff.const_smul R) (congrArg (fun a => R • a) h.zero.symm)
  rw [(E.round_read hp _).1] at hh
  exact hh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem LabelJet.launch_jet (h : E.LabelJet c v) (hs : H.GoodSphere R)
    (hp : H.coverPoint x0 E.finish ∈ (extChartAt STModel p).source) (hk : k = r • E.endTangent) :
    ∃ P, H.PhaseJet (H.coverPoint x0 E.finish,k) (E.spatial (R • v)) P (E.launch r ∘ c) ∧
      E.EndShape k (E.spatial (R • v)) P ∧
      E.endMetric k (E.spatial (R • v)) = 0 ∧ E.endMetric k P = 0 := by
  obtain ⟨d,hd⟩ := h.launch_deriv hs hp r
  have hK := h.launch_eq hs hp hk
  have hH := h.launch_properties hs hp r
  unfold LaunchGood at hH
  let G := coordTensor H.g p
  let u := R • E.final.val
  let z := E.readMap p u
  let V := E.spatial (R • v)
  let D := d + chartGamma G z (E.writeAt p V) (E.writeAt p k)
  let P : SpaceTimeModel := chartBackward p (H.coverPoint x0 E.finish) D
  have hP : D = E.writeAt p P := (chartForward_backward _ _ hp D).symm
  have ht : inner ℝ E.final.val (R • v) = 0 := by rw [real_inner_smul_right,h.perp,mul_zero]
  have h₀ : (fun s => R • c s) 0 = u := congrArg (fun a => R • a) h.zero
  have hy : (fun s => E.readMap p (R • c s)) 0 = z := congrArg (E.readMap p) h₀
  have hz : z = extChartAt STModel p (H.coverPoint x0 E.finish) :=
    congrArg (extChartAt STModel p) E.finish_read.symm
  have hx := h.read_jet hp
  have hg := E.metric_at p hp
  refine ⟨P,?_,E.shape_of_normal hp ht h₀ (h.diff.const_smul R) (hH.mono fun _ a => a.1)
    hK hd hP (hH.mono fun _ a => a.2.2.2),?_,?_⟩
  · apply phaseJet_of_chart (p:=p) (w:=(E.writeAt p V,d)) _ _ hp _ rfl _
    · rw [comp_apply,h.zero,launch,E.end_state,hk];rfl
    · unfold ContinuousAt
      rw [show (Prod.fst ∘ E.launch r ∘ c) 0 = H.coverPoint x0 E.finish from by
        rw [comp_apply,comp_apply,h.zero,launch,E.end_state];rfl]
      exact h.tends
    · exact (hx.prodMk hd).congr_of_eventuallyEq (hH.mono fun _ a => a.2.1)
    · change d + chartGamma G (extChartAt STModel p (H.coverPoint x0 E.finish))
        (E.writeAt p k) (E.writeAt p V) = E.writeAt p P
      rw [← hz,hg.torsion]
      exact hP
  · have ha := hH.self_of_nhds.2.2.2 (R • v)
    rw [h.zero,real_inner_smul_left,ht,mul_zero] at ha
    have hb := ha rfl
    change r • H.helm p (E.time,R • c 0) (c 0) = E.writeAt p k at hK
    rw [h.zero] at hK
    rw [hK, (E.round_read hp _).1, E.round_pair hp] at hb
    exact hb
  · let N : ℝ → SpaceTimeModel := E.launchK p r c
    let m : ℝ → ℝ := fun s => chartB G (E.readMap p (R • c s)) (N s) (N s)
    have hm₀ : ∀ᶠ s in 𝓝 (0:ℝ), m s = 0 := by
      filter_upwards [hH] with a ha
      have hh := ha.2.2.1
      simpa only [m,N,launchK,G,SpaceModel] using hh
    have hm := (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hm₀
    have hpDer := hg.pair_deriv (u:=N) (v:=N) hx hy hd hd
    have he := hpDer.unique hm
    change chartB G z (d + chartGamma G z (E.writeAt p V) (E.launchK p r c 0))
        (E.launchK p r c 0) +
      chartB G z (E.launchK p r c 0)
        (d + chartGamma G z (E.writeAt p V) (E.launchK p r c 0)) = 0 at he
    rw [hK] at he
    change chartB G z D (E.writeAt p k) + chartB G z (E.writeAt p k) D = 0 at he
    rw [hP] at he
    have he' : E.endMetric P k + E.endMetric k P = 0 :=
      (congrArg₂ (fun a b : ℝ => a+b) (E.round_pair hp P k) (E.round_pair hp k P)).symm.trans he
    have hm : E.endMetric P k = E.endMetric k P := actualMetric_symmetry H.g H.lorentz _ _ _
    linarith only [he',hm]

end ActualSphereRay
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
namespace ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y z : actualPathClassCover x0} {R : ℝ} {hR : H.R < R} (E : H.ActualSphereRay x0 hR)

def ScreenJet (x : actualPathClassCover x0) (k : SpaceTimeModel)
    (f : PhaseMap M) (c : ℝ → EuclideanSpace ℝ (Fin 3)) (J P : SpaceTimeModel) : Prop :=
  H.PhaseJet (H.coverPoint x0 x,k) J P (f ∘ c) ∧
    H.g (H.coverPoint x0 x) k J = 0 ∧ H.g (H.coverPoint x0 x) k P = 0

def TraceAt (x : actualPathClassCover x0) (k : SpaceTimeModel)
    (f : PhaseMap M) : Prop :=
  ∀ ⦃c d : ℝ → SpaceModel⦄ ⦃v w : SpaceModel⦄, E.LabelJet c v → E.LabelJet d w →
  ∃ J P K Q, ScreenJet (H:=H) x k f c J P ∧ ScreenJet (H:=H) x k f d K Q ∧
    E.UpperTrace x k J P K Q

def BaseAt (x : actualPathClassCover x0) (k : SpaceTimeModel)
    (f : PhaseMap M) : Prop :=
  ∀ ⦃c d : ℝ → SpaceModel⦄ ⦃v w : SpaceModel⦄, E.LabelJet c v → E.LabelJet d w →
  ∃ J P K Q, ScreenJet (H:=H) x k f c J P ∧ ScreenJet (H:=H) x k f d K Q ∧
    E.BaseTrace x k J P K Q

variable {E} {k : SpaceTimeModel} {f : PhaseMap M} {c : ℝ → EuclideanSpace ℝ (Fin 3)} {J P : SpaceTimeModel}

theorem ScreenJet.scale (h : ScreenJet (H:=H) x k f c J P) (r : ℝ) :
    ScreenJet (H:=H) x (r • k) (phaseScale r ∘ f) c J (r • P) := by
  have aux (B : ChartBilinear) (hj : B k J = 0) (hp : B k P = 0) :
      B (r • k) J = 0 ∧ B (r • k) (r • P) = 0 := by
    simp only [map_smul,smul_apply,hj,hp,smul_zero,and_self]
  exact ⟨h.1.rescale r,aux (H.g (H.coverPoint x0 x)) h.2.1 h.2.2⟩

theorem TraceAt.scale (h : E.TraceAt x k f) {r : ℝ} (hr : 0 < r) :
    E.TraceAt x (r • k) (phaseScale r ∘ f) := by
  intro c d v w hc hd
  obtain ⟨J,P,K,Q,hj,hk,ht⟩ := h hc hd
  exact ⟨J,_,K,_,hj.scale _,hk.scale _,ht.scale hr⟩

theorem TraceAt.base (h : E.TraceAt x k f) : E.BaseAt x k f := by
  intro c d v w hc hd
  obtain ⟨J,P,K,Q,hj,hk,ht⟩ := h hc hd
  exact ⟨J,P,K,Q,hj,hk,ht.asBase⟩

theorem BaseAt.pull {L : H.NormalLeg x0 x y} (h : E.BaseAt y L.k1 f)
    (hn : L.world = 0) :
    E.TraceAt x L.k0 (L.retreat ∘ f) := by
  intro c d v w hc hd
  obtain ⟨J,P,K,Q,hj,hk,ht⟩ := h hc hd
  obtain ⟨X,U,j,a,hx,h₁⟩ := L.retreat_jet hj.1 hj.2.1 hj.2.2
  obtain ⟨Y,V,l,b,hy,h₂⟩ := L.retreat_jet hk.1 hk.2.1 hk.2.2
  exact ⟨X,U,Y,V,⟨hx,h₁.source_perp⟩,⟨hy,h₂.source_perp⟩,ht.step hn h₁ h₂⟩

theorem launch_base (hs : H.GoodSphere R)
    (L : H.NormalLeg x0 x E.finish) (hx : H.coverReach x0 E.start x)
    {r : ℝ} (he : (show SpaceTimeModel from L.k1) = r • E.endTangent) :
    E.BaseAt E.finish L.k1 (E.launch r) := by
  intro c d v w hc hd
  let p := H.coverPoint x0 E.finish
  have hp : H.coverPoint x0 E.finish ∈ (extChartAt STModel p).source := mem_extChartAt_source p
  obtain ⟨P,hj,h₁,h₂⟩ := hc.launch_jet hs hp he
  obtain ⟨Q,hk,h₃,h₄⟩ := hd.launch_jet hs hp he
  exact ⟨_,P,_,Q,⟨hj,h₂⟩,⟨hk,h₄⟩,E.sphere_base hs L hx h₁ h₃⟩

end ActualSphereRay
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
namespace ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y z : actualPathClassCover x0} {R : ℝ} {hR : H.R < R} (E : H.ActualSphereRay x0 hR)

variable {E} {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}

theorem Shot.trace (h : E.Shot x s k f) (hs : H.GoodSphere R)
    (hx : H.coverReach x0 E.start x) : E.TraceAt x k f := by
  induction h with
  | @last x L r hr he =>
    have hn := L.null_of_achronal (E.no_strict_link hx Relation.ReflTransGen.refl)
    exact ((launch_base hs L hx he).pull hn).scale (inv_pos.mpr hr)
  | @cons x y L r s k f tail hr he ih =>
    have hn := L.null_of_achronal (E.no_strict_link hx tail.reach)
    have ht := (ih (Relation.ReflTransGen.trans hx L.link)).scale hr
    rw [← he] at ht
    exact (ht.base.pull hn).scale (inv_pos.mpr hr)

end ActualSphereRay
end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualSphereRay.LabelJet.tends
#print axioms EMClassification.ClassificationInput.ActualSphereRay.LabelJet.launch_deriv
#print axioms EMClassification.ClassificationInput.ActualSphereRay.LabelJet.launch_eq
#print axioms EMClassification.ClassificationInput.ActualSphereRay.launch_good
#print axioms EMClassification.ClassificationInput.ActualSphereRay.LabelJet.launch_properties
#print axioms EMClassification.ClassificationInput.ActualSphereRay.LabelJet.read_jet
#print axioms EMClassification.ClassificationInput.ActualSphereRay.LabelJet.launch_jet
#print axioms EMClassification.ClassificationInput.ActualSphereRay.ScreenJet.scale
#print axioms EMClassification.ClassificationInput.ActualSphereRay.TraceAt.scale
#print axioms EMClassification.ClassificationInput.ActualSphereRay.TraceAt.base
#print axioms EMClassification.ClassificationInput.ActualSphereRay.BaseAt.pull
#print axioms EMClassification.ClassificationInput.ActualSphereRay.launch_base
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.trace
