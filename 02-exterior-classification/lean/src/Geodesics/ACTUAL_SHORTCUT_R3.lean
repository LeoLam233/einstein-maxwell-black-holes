import GEODESIC_ACTUAL_JOINT_COMPACT_R2
import GEODESIC_ACTUAL_NEGATIVE_SECOND_R3
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import GEODESIC_ACTUAL_WAVE_R2

open Set Filter Function
open scoped Topology
namespace EMClassification

structure SecondFamily (x v a : ℝ → SpaceTimeModel) (f df : ℝ → ℝ → SpaceTimeModel) : Prop where
  val : ∀ t, f 0 t = x t
  dval : ∀ t, df 0 t = v t
  param : ∀ᶠ e in 𝓝 (0:ℝ), ∀ t, HasDerivAt (fun s => f s t) (df e t) e
  joint : ∀ t ∈ Icc (0:ℝ) 1, JointFirst f t (v t) ∧ JointFirst df t (a t)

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
namespace NormalLeg
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y : actualPathClassCover x0} (L : H.NormalLeg x0 x y)

variable {L} {X Y : SpaceTimeModel} {u a : ℝ → SpaceTimeModel}
    {f p g q : ℝ → ℝ → SpaceTimeModel}

/-- Apply strict differentiability to two moving states. This controls
the sign uniformly even though ε-derivatives of the given endpoint
curves are only required to be differentiable at zero. -/
theorem Trial.slot_negative (h : L.Trial X Y u) (hn : L.world = 0)
    (hf : SecondFamily L.path u a f p) (hg : SecondFamily L.vel (_root_.deriv u) (_root_.deriv a) g q)
    (ha : ∀ t ∈ Icc (0:ℝ) 1, L.mixed u a t < 0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1,
      speedSlot L.D.G ((f e t,g e t),(p e t,q e t)) < 0 := by
  apply joint_compact
  intro t ht
  have hj := ((hf.joint t ht).1.prod (hg.joint t ht).1).prod
    ((hf.joint t ht).2.prod (hg.joint t ht).2)
  have hs : ContDiffAt ℝ 1 (speedSlot L.D.G) ((f 0 t,g 0 t),(p 0 t,q 0 t)) := by
    rw [hf.val]
    exact speedSlot_smooth H.g H.g_smooth H.lorentz L.D.center (L.D.sub (L.arc_true t ht).1)
  have hh := hj.comp (hs.hasStrictFDerivAt (by decide))
  apply hh.neg
  · rw [hf.val,hg.val,hf.dval,hg.dval] at hs ⊢
    rw [mixedSlot_fderiv (L.connection_near t ht).self_of_nhds
      (hs.differentiableAt (by decide))]
    exact ha t ht
  intro s hs'
  rw [hf.val,hg.val,hf.dval,hg.dval]
  exact h.zero_slot hn _ hs'

theorem family_future (hf : SecondFamily L.path u a f p)
    (hg : SecondFamily L.vel (_root_.deriv u) (_root_.deriv a) g q) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1,
      f e t ∈ L.D.O ∧ chartB L.D.G (f e t) (g e t) (L.D.V (f e t)) < 0 := by
  apply joint_compact
  intro t ht
  have hz : L.path t ∈ L.D.O := (L.arc_true t ht).1
  have hu := (hf.joint t ht).1.varied
  have hv := (hg.joint t ht).1.varied
  rw [hf.val t] at hu
  rw [hg.val t] at hv
  have hB := (actualChartB_smooth H.g H.g_smooth L.D.center).continuousOn.continuousAt
    ((isOpen_extChartAt_target L.D.center).mem_nhds (L.D.sub hz))
  have hV := L.D.cone.continuous.continuousAt (L.D.openO.mem_nhds hz)
  have hw' : ContinuousAt (fun z : GeodesicState => chartB L.D.G z.1 z.2 (L.D.V z.1))
      (L.path t,L.vel t) :=
    ((hB.comp (f:=(@Prod.fst SpaceTimeModel SpaceTimeModel)) (x:=(L.path t,L.vel t)) continuousAt_fst).clm_apply continuousAt_snd).clm_apply (hV.comp (f:=(@Prod.fst SpaceTimeModel SpaceTimeModel)) (x:=(L.path t,L.vel t)) continuousAt_fst)
  have hw := hw'.tendsto.comp (hu.prodMk_nhds hv)
  exact (hu.eventually (L.D.openO.eventually_mem hz)).and
    (hw.eventually (gt_mem_nhds (L.arc_causal _ ht).2))

theorem Trial.timelike (h : L.Trial X Y u) (hn : L.world = 0)
    (hf : SecondFamily L.path u a f p) (hg : SecondFamily L.vel (_root_.deriv u) (_root_.deriv a) g q)
    (ha : ∀ t ∈ Icc (0:ℝ) 1, L.mixed u a t < 0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1,
      f e t ∈ L.D.O ∧ ChartTimelike L.D.G L.D.V (f e t) (g e t) := by
  have he := ((hf.param.and hg.param).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).and
    ((family_future hf hg).and (h.slot_negative hn hf hg ha))
  filter_upwards [eventually_segment he] with e heu t ht
  have he' := heu.2 e ⟨heu.1,le_rfl⟩
  obtain ⟨hm,hfut⟩ := he'.2.1 t ht
  refine ⟨hm,?_,hfut⟩
  let B := fun r => sqSpeed L.D.G (f r t,g r t)
  have h₀ : B 0 = 0 := by unfold B;rw [hf.val,hg.val];exact L.arc_null hn t ht
  have hc : ContinuousAt B 0 := by
    have hh : MetricConnectionAt L.D.G (f 0 t) := by
      rw [hf.val];exact (L.connection_near t ht).self_of_nhds
    exact (speed_slot_deriv (hf.param.self_of_nhds t) (hg.param.self_of_nhds t) hh).continuousAt
  change B e < 0
  rw [← h₀]
  apply decrease_on_segment heu.1 hc
  intro r hr
  obtain ⟨⟨hfr,hgr⟩,hu,hd⟩ := heu.2 _ hr
  have hj : MetricConnectionAt L.D.G (f r t) :=
    actualMetricConnectionAt H.g H.g_smooth H.lorentz L.D.center _ (L.D.sub (hu _ ht).1)
  exact ⟨_,mul_neg_of_pos_of_neg (by norm_num : (0:ℝ)<2) (hd _ ht),
    speed_slot_deriv (hfr t) (hgr t) hj⟩

end NormalLeg
end
end ClassificationInput
end EMClassification

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

theorem wave_interval_zero (x v a l r : ℝ → SpaceTimeModel) (e : ℝ) :
    wave x v a (fun s => 1-s) id l r e 0 = jetPoly (x 0) (v 0) (a 0) e + l e := by
  simp only [wave,id_eq,sub_zero,one_smul,zero_smul,add_zero]

theorem wave_interval_one (x v a l r : ℝ → SpaceTimeModel) (e : ℝ) :
    wave x v a (fun s => 1-s) id l r e 1 = jetPoly (x 1) (v 1) (a 1) e + r e := by
  simp only [wave,id_eq,sub_self,one_smul,zero_smul,add_zero]

theorem wave_interval_deriv {x v a : ℝ → SpaceTimeModel} (l r : ℝ → SpaceTimeModel) (e t : ℝ)
    {k : ℝ → SpaceTimeModel} (hx : HasDerivAt x (k t) t) (hv : DifferentiableAt ℝ v t)
    (ha : DifferentiableAt ℝ a t) :
    HasDerivAt (wave x v a (fun s => 1-s) id l r e)
      (wave k (deriv v) (deriv a) (fun _ => -1) (fun _ => 1) l r e t) t := by
  have hL : HasDerivAt (fun s => (1-s) • l e) ((-1:ℝ) • l e) t :=
    ((hasDerivAt_id' t).const_sub (1:ℝ)).smul_const (l e)
  have hR : HasDerivAt (fun s => s • r e) ((1:ℝ) • r e) t :=
    (hasDerivAt_id' t).smul_const (r e)
  have hQ : HasDerivAt (fun s => jetPoly (x s) (v s) (a s) e)
      (jetPoly (k t) (deriv v t) (deriv a t) e) t :=
    (hx.add (hv.hasDerivAt.const_smul e)).add (ha.hasDerivAt.const_smul (e^2/2))
  exact (hQ.add hL).add hR

theorem wave_family {x v a l r : ℝ → SpaceTimeModel} {α β : ℝ → ℝ}
    (hl : FlatJet l) (hr : FlatJet r) (hx : ContinuousOn x (Icc (0:ℝ) 1))
    (hv : ContinuousOn v (Icc (0:ℝ) 1)) (ha : ContinuousOn a (Icc (0:ℝ) 1))
    (hα : Continuous α) (hβ : Continuous β) :
    SecondFamily x v a (wave x v a α β l r) (waveDot v a α β l r) :=
  ⟨wave_at_zero hl hr _ _ _ _ _,waveDot_at_zero hl hr _ _ _ _,
    wave_param_deriv hl hr _ _ _ _ _,fun t ht => wave_joint hl hr (hx t ht) (hv t ht) (ha t ht)
      hα.continuousWithinAt hβ.continuousWithinAt⟩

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
namespace NormalLeg
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y : actualPathClassCover x0} (L : H.NormalLeg x0 x y)

theorem real_shortcut {a b : actualPathClassCover x0}
    (ha : a ∈ L.D.site) (hb : b ∈ L.D.site) (f g : ℝ → SpaceTimeModel)
    (hf : f 0 = L.D.coord a) (hg : f 1 = L.D.coord b)
    (h : ∀ t ∈ Icc (0:ℝ) 1, f t ∈ L.D.O ∧ ChartTimelike L.D.G L.D.V (f t) (g t))
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t) :
    H.coverStrict x0 a b := by
  apply (L.D.strict a ha b hb).mpr
  apply Relation.TransGen.single
  have hc : ContinuousOn f (Icc (0:ℝ) 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hm : MapsTo f (Icc (0:ℝ) 1) L.D.chart.target := fun t ht => L.D.sub (h t ht).1
  refine ⟨L.D.chart.symm ∘ f,(congrArg L.D.chart.symm hf).trans (L.D.base ha),
    (congrArg L.D.chart.symm hg).trans (L.D.base hb),
    (continuousOn_extChartAt_symm L.D.center).comp hc hm,?_⟩
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨hd',hv⟩ := inverseChart_velocity L.D.center (hd t ht') (hm ht')
  refine ⟨hd',?_⟩
  rw [hv]
  exact (chartTimelike_iff H.g H.timeDirection L.D.center _ (hm ht') _).mp (h _ ht').2

variable {L} {X Y W Z : SpaceTimeModel} {u a l r : ℝ → SpaceTimeModel}
    {c d : ℝ → actualPathClassCover x0}

set_option maxHeartbeats 700000 in
set_option maxRecDepth 3000 in
theorem Trial.perturb (h : L.Trial X Y u) (hn : L.world = 0)
    (ha : LegC1 a) (hl : FlatJet l) (hr : FlatJet r)
    (hneg : ∀ t ∈ Icc (0:ℝ) 1, L.mixed u a t < 0)
    (hc : H.CoverJet2 x0 x X W c) (hd : H.CoverJet2 x0 y Y Z d)
    (hleft : ∀ e, jetPoly (L.path 0) (u 0) (a 0) e + l e = L.D.coord (c e))
    (hright : ∀ e, jetPoly (L.path 1) (u 1) (a 1) e + r e = L.D.coord (d e)) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), H.coverStrict x0 (c e) (d e) := by
  let f := wave L.path u a (fun s => 1-s) id l r
  let g := wave L.vel (_root_.deriv u) (_root_.deriv a) (fun _ => -1) (fun _ => 1) l r
  have hx := wave_family hl hr L.path_cont h.c1.cont ha.cont
    (show Continuous (fun s : ℝ => 1-s) by fun_prop) continuous_id
  have hv := wave_family hl hr L.vel_cont h.c1.dcont ha.dcont
    (show Continuous (fun _ : ℝ => (-1:ℝ)) from continuous_const)
    (show Continuous (fun _ : ℝ => (1:ℝ)) from continuous_const)
  have hm : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1,
      f e t ∈ L.D.O ∧ ChartTimelike L.D.G L.D.V (f e t) (g e t) :=
    h.timelike hn hx hv hneg
  have hc' : ∀ᶠ e in 𝓝 (0:ℝ), c e ∈ L.D.site :=
    hc.cont.eventually (L.D.openSite.eventually_mem (hc.val.symm ▸ L.src))
  have hd' : ∀ᶠ e in 𝓝 (0:ℝ), d e ∈ L.D.site :=
    hd.cont.eventually (L.D.openSite.eventually_mem (hd.val.symm ▸ L.dst))
  filter_upwards [hm,hc'.filter_mono nhdsWithin_le_nhds,hd'.filter_mono nhdsWithin_le_nhds]
    with e he hec hed
  refine L.real_shortcut hec hed (f e) (g e) ?_ ?_ he ?_
  · exact (wave_interval_zero L.path u a l r e).trans (hleft e)
  · exact (wave_interval_one L.path u a l r e).trans (hright e)
  intro t ht
  have hx' : HasDerivAt L.path (L.vel t) t := L.arc_true.position_jet ht
  exact wave_interval_deriv l r e t (k:=L.vel) hx' (h.c1.diff t ht) (ha.diff t ht)

end NormalLeg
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
namespace NormalLeg
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y : actualPathClassCover x0} (L : H.NormalLeg x0 x y)

variable {L} {X Y W Z : SpaceTimeModel} {u : ℝ → SpaceTimeModel}
    {c d : ℝ → actualPathClassCover x0}

theorem Trial.start_read (h : L.Trial X Y u) (hc : H.CoverJet2 x0 x X W c) :
    ∃ a : SpaceTimeModel,
      ActualJet2 (L.D.coord ∘ c) 0 (u 0) a ∧
      L.pointBoundary 0 (u 0) a = H.g (H.coverPoint x0 x) L.k0 W := by
  obtain ⟨a,ha,he⟩ := hc.phys.read L.D.center (L.D.at_source L.src)
  rw [h.initial]
  have h' : a + chartGamma L.D.G (L.path 0) (L.srcWrite X) (L.srcWrite X) = L.srcWrite W := by
    rw [L.path_zero]
    rw [jetAcceleration,chartGamma_geodesic,sub_neg_eq_add] at he
    exact he
  refine ⟨a,ha,?_⟩
  rw [pointBoundary,h',L.src_pair_k]

theorem Trial.end_read (h : L.Trial X Y u) (hd : H.CoverJet2 x0 y Y Z d) :
    ∃ b : SpaceTimeModel,
      ActualJet2 (L.D.coord ∘ d) 0 (u 1) b ∧
      L.pointBoundary 1 (u 1) b = H.g (H.coverPoint x0 y) L.k1 Z := by
  obtain ⟨b,hb,he⟩ := hd.phys.read L.D.center (L.D.at_source L.dst)
  rw [h.terminal]
  have h' : b + chartGamma L.D.G (L.path 1) (L.dstWrite Y) (L.dstWrite Y) = L.dstWrite Z := by
    rw [L.path_one]
    rw [jetAcceleration,chartGamma_geodesic,sub_neg_eq_add] at he
    exact he
  refine ⟨b,hb,?_⟩
  rw [pointBoundary,h',L.dst_pair_k]

/-- The free-endpoint index criterion on one genuine lifted null arc.
The curves at its endpoints are prescribed, not varied post hoc. -/
theorem Trial.shortcut (h : L.Trial X Y u) (hn : L.world = 0)
    (hc : H.CoverJet2 x0 x X W c) (hd : H.CoverJet2 x0 y Y Z d)
    (hI : H.g (H.coverPoint x0 y) L.k1 Z < H.g (H.coverPoint x0 x) L.k0 W + L.gain u) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), H.coverStrict x0 (c e) (d e) := by
  obtain ⟨a₀,h₀,e₀⟩ := h.start_read hc
  obtain ⟨a₁,h₁,e₁⟩ := h.end_read hd
  rw [← e₁,← e₀] at hI
  obtain ⟨a,ha,ha₀,ha₁,hneg⟩ := h.negative_second hn a₀ a₁ hI
  have hl := remJet_flat h₀ (x:=L.path 0)
    ((congrArg L.D.coord hc.val).trans L.path_zero.symm)
  have hr := remJet_flat h₁ (x:=L.path 1)
    ((congrArg L.D.coord hd.val).trans L.path_one.symm)
  refine h.perturb hn ha hl hr hneg hc hd ?_ ?_
  · intro e
    rw [ha₀,remJet,Pi.sub_apply,comp_apply]
    abel
  · intro e
    rw [ha₁,remJet,Pi.sub_apply,comp_apply]
    abel

end NormalLeg
end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.NormalLeg.Trial.slot_negative
#print axioms EMClassification.ClassificationInput.NormalLeg.family_future
#print axioms EMClassification.ClassificationInput.NormalLeg.Trial.timelike
#print axioms EMClassification.wave_interval_zero
#print axioms EMClassification.wave_interval_one
#print axioms EMClassification.wave_interval_deriv
#print axioms EMClassification.wave_family
#print axioms EMClassification.ClassificationInput.NormalLeg.real_shortcut
#print axioms EMClassification.ClassificationInput.NormalLeg.Trial.perturb
#print axioms EMClassification.ClassificationInput.NormalLeg.Trial.start_read
#print axioms EMClassification.ClassificationInput.NormalLeg.Trial.end_read
#print axioms EMClassification.ClassificationInput.NormalLeg.Trial.shortcut
