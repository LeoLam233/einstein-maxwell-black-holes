import RAY_ACTUAL_TRACE_TRANSPORT_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

def roundForm (G : Cov2) (f : SpaceModel → SpaceTimeModel) (R : ℝ)
    (a v w : SpaceModel) : SpaceTimeModel :=
  let x := R • a
  fderiv ℝ (fderiv ℝ f) x v w +
    chartGamma G (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) -
    (inner ℝ v w / R) • fderiv ℝ f x a

theorem round_difference {G : Cov2} {f : SpaceModel → SpaceTimeModel} {R : ℝ} {a : SpaceModel}
    (hf : ContDiffAt ℝ (1+1) f (R • a)) (hg : MetricConnectionAt G (f (R • a))) (v w : SpaceModel) :
    roundForm G f R a (w-v) (w-v) =
      roundForm G f R a w w - roundForm G f R a v w - roundForm G f R a v w + roundForm G f R a v v := by
  have hs := hf.isSymmSndFDerivAt (by simp;decide) w v
  unfold roundForm
  simp only [map_sub,sub_apply,inner_sub_left,inner_sub_right,sub_div,sub_smul,
    real_inner_comm v w,hs,hg.torsion (fderiv ℝ f (R • a) w) (fderiv ℝ f (R • a) v)]
  abel

theorem sphere_projected_vector {q : ℝ → SpaceModel} {R : ℝ} {a v w : SpaceModel}
    (hr : 0 < R) (h₀ : q 0 = R • a) (hq : HasDerivAt q v 0)
    (hm : ∀ᶠ s in 𝓝 (0:ℝ), ‖q s‖ = R) (hw : inner ℝ a w = 0) :
    ∃ W : ℝ → SpaceModel, W 0 = w ∧ HasDerivAt W (-(inner ℝ v w / R) • a) 0 ∧
      ∀ᶠ s in 𝓝 (0:ℝ), inner ℝ (q s) (W s) = 0 := by
  let g := fun s => inner ℝ w (q s) / R^2
  have hz : g 0 = 0 := by
    rw [show g 0 = inner ℝ w (q 0) / R^2 from rfl,h₀,real_inner_smul_right,
      real_inner_comm a w,hw,mul_zero,zero_div]
  have hd : HasDerivAt g (inner ℝ w v / R^2) 0 :=
    ((innerSL ℝ w).hasFDerivAt.comp_hasDerivAt 0 hq).div_const _
  refine ⟨fun s => w - g s • q s,by dsimp only; rw [hz,zero_smul,sub_zero],?_,?_⟩
  · have he := (hd.smul hq).const_sub w
    rw [hz,h₀,zero_smul,zero_add,smul_smul,real_inner_comm v w,
      show inner ℝ v w / R^2 * R = inner ℝ v w / R from by field_simp,← neg_smul] at he
    exact he
  filter_upwards [hm] with s hs
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hs]
  unfold g
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne'),real_inner_comm,sub_self]

theorem orthogonal_pair_jet {G : Cov2} {x k V : ℝ → SpaceTimeModel}
    {y d p w : SpaceTimeModel}
    (h : MetricConnectionAt G y) (hx : HasDerivAt x d 0) (hy : x 0 = y)
    (hk : HasDerivAt k p 0) (hv : HasDerivAt V w 0)
    (hn : ∀ᶠ s in 𝓝 (0:ℝ), chartB G (x s) (k s) (V s) = 0) :
    chartB G y (p + chartGamma G y d (k 0)) (V 0) +
    chartB G y (k 0) (w + chartGamma G y d (V 0)) = 0 := by
  exact (h.pair_deriv hx hy hk hv).unique ((hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq hn)

theorem tangent_round_jet {f : SpaceModel → SpaceTimeModel}
    {R : ℝ} {a v w : SpaceModel} {q W : ℝ → SpaceModel}
    (h₀ : q 0 = R • a) (hq : HasDerivAt q v 0) (hW : W 0 = w)
    (hd : HasDerivAt W (-(inner ℝ v w / R) • a) 0)
    (hf : ContDiffAt ℝ (1+1) f (R • a)) :
    HasDerivAt (fun s => fderiv ℝ f (q s) (W s))
      (fderiv ℝ (fderiv ℝ f) (R • a) v w -
        (inner ℝ v w / R) • fderiv ℝ f (R • a) a) 0 := by
  have he := ((hf.fderiv_right_succ.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hq h₀.symm).clm_apply hd
  dsimp only [comp_apply] at he
  rw [h₀,hW,map_smul,neg_smul,← sub_eq_add_neg] at he
  exact he

set_option maxHeartbeats 450000 in
theorem normal_round_derivative {G : Cov2} {f : SpaceModel → SpaceTimeModel}
    {R : ℝ} {a v : SpaceModel} {q : ℝ → SpaceModel} {K : ℝ → SpaceTimeModel}
    {p : SpaceTimeModel}
    (hr : 0 < R) (h₀ : q 0 = R • a) (hq : HasDerivAt q v 0)
    (hm : ∀ᶠ s in 𝓝 (0:ℝ), ‖q s‖ = R)
    (hf : ContDiffAt ℝ (1+1) f (R • a)) (hg : MetricConnectionAt G (f (R • a)))
    (hK : HasDerivAt K p 0)
    (hn : ∀ᶠ s in 𝓝 (0:ℝ), ∀ w, inner ℝ (q s) w = 0 →
      chartB G (f (q s)) (K s) (fderiv ℝ f (q s) w) = 0)
    (w : SpaceModel) (hw : inner ℝ a w = 0) :
    let x := R • a
    let D := p + chartGamma G (f x) (fderiv ℝ f x v) (K 0)
    chartB G (f x) D (fderiv ℝ f x w) + chartB G (f x) (K 0) (roundForm G f R a v w) = 0 := by
  obtain ⟨W,hW,hd,ht⟩ := sphere_projected_vector hr h₀ hq hm hw
  have hx := (hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hq h₀.symm
  have hy := tangent_round_jet h₀ hq hW hd hf
  have hn' : ∀ᶠ s in 𝓝 (0:ℝ), chartB G ((f ∘ q) s) (K s) (fderiv ℝ f (q s) (W s)) = 0 := by
    filter_upwards [hn,ht] with s hs hv
    exact hs _ hv
  have he := orthogonal_pair_jet hg hx (congrArg f h₀) hK hy hn'
  rw [h₀,hW,sub_add_eq_add_sub] at he
  exact he

end
end EMClassification

open Set Filter Function
open scoped Topology
namespace EMClassification

theorem roundJet {G : Cov2} {R : ℝ} {a : ActualEndUnitSphere} {v : SpaceModel}
    {f : SpaceModel → SpaceTimeModel} {V A : SpaceTimeModel}
    (hr : 0 < R) (hf : ContDiffAt ℝ (1+1) f (R • a.val))
    (hj : ActualJet2 (f ∘ sphereMotion R a v) 0 V A) :
    fderiv ℝ f (R • a.val) v = V ∧
      roundForm G f R a.val v v = jetAcceleration G (f (R • a.val)) V A := by
  have hu := sphereMotion_twoJet hr a v
  have he := hu.comp (f:=f) (by rw [sphereMotion_zero];exact hf)
  rw [sphereMotion_zero] at he
  have hx := he.first.unique hj.first
  have ha := he.second.unique hj.second
  refine ⟨hx,?_⟩
  rw [← hx,← ha,jetAcceleration,chartGamma_geodesic,sub_neg_eq_add]
  unfold roundForm
  rw [real_inner_self_eq_norm_sq,map_smul,neg_smul]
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
namespace ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y z : actualPathClassCover x0} {R : ℝ} {hR : H.R < R} (E : H.ActualSphereRay x0 hR)

open scoped ContDiff

def readMap (p : M) : SpaceModel → SpaceTimeModel :=
  extChartAt STModel p ∘ (H.flow.eval E.time ∘ H.selectedEnd.ι)
abbrev writeAt (p : M) : SpaceTimeModel →L[ℝ] SpaceTimeModel :=
  chartForward p (H.coverPoint x0 E.finish)

theorem finish_read : H.coverPoint x0 E.finish = H.tailSweep (E.time,R • E.final.val) :=
  E.end_read E.final

theorem map_smooth {p : M} (hp : H.coverPoint x0 E.finish ∈ (extChartAt STModel p).source) :
    ContDiffAt ℝ (1+1) (E.readMap p) (R • E.final.val) := by
  have hx := hR.trans_eq (H.actualSphereRadius_eq hR E.final).symm
  have ho : IsOpen {y : SpaceModel | H.selectedEnd.R₀ < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hi := H.selectedEnd.smooth.contMDiffAt (ho.mem_nhds (H.beyond_original_radius.trans hx))
  rw [E.finish_read] at hp
  have he : ContMDiffAt STModel STModel ∞ (extChartAt STModel p) (H.tailSweep (E.time,R • E.final.val)) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hp)
  have hc : ContMDiffAt CutModel STModel ∞ (H.flow.eval E.time ∘ H.selectedEnd.ι) (R • E.final.val) :=
    (H.metric_stationary E.time).1.contMDiffAt.comp _ hi
  have hm : ContMDiffAt CutModel STModel ∞ (E.readMap p) (R • E.final.val) :=
    he.comp (f:=H.flow.eval E.time ∘ H.selectedEnd.ι) (R • E.final.val) hc
  exact hm.contDiffAt.of_le (by simp)

theorem round_read {p : M} (hp : H.coverPoint x0 E.finish ∈ (extChartAt STModel p).source)
    (v : SpaceModel) :
    fderiv ℝ (E.readMap p) (R • E.final.val) v = E.writeAt p (E.spatial v) ∧
    roundForm (coordTensor H.g p) (E.readMap p) R E.final.val v v = E.writeAt p (E.endAcc v) := by
  have hm : H.PhysicalJet2 (H.coverPoint x0 E.finish) (E.spatial v) (E.endAcc v)
      (H.flow.eval E.time ∘ (H.selectedEnd.ι ∘ sphereMotion R E.final v)) := by
    rw [E.finish_read]
    exact sphereMotion_physical hR E.final E.time v
  obtain ⟨a,ha,he⟩ := hm.read p hp
  have hq := roundJet (G:=coordTensor H.g p) (a:=E.final) (v:=v)
    (H.actualSphereRadius_pos hR) (E.map_smooth hp) ha
  have hb : E.readMap p (R • E.final.val) = extChartAt STModel p (H.coverPoint x0 E.finish) :=
    congrArg (extChartAt STModel p) E.finish_read.symm
  rw [hb] at hq
  exact ⟨hq.1,hq.2.trans he⟩

theorem round_pair {p : M} (hp : H.coverPoint x0 E.finish ∈ (extChartAt STModel p).source)
    (U V : SpaceTimeModel) :
    chartB (coordTensor H.g p) (E.readMap p (R • E.final.val)) (E.writeAt p U) (E.writeAt p V) =
      E.endMetric U V := by
  have hb : E.readMap p (R • E.final.val) = extChartAt STModel p (H.coverPoint x0 E.finish) :=
    congrArg (extChartAt STModel p) E.finish_read.symm
  rw [hb]
  exact H.chartPair p hp U V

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

theorem metric_at (p : M) (hp : H.coverPoint x0 E.finish ∈ (extChartAt STModel p).source) :
    MetricConnectionAt (coordTensor H.g p) (E.readMap p (R • E.final.val)) := by
  have he : E.readMap p (R • E.final.val) = extChartAt STModel p (H.coverPoint x0 E.finish) :=
    congrArg (extChartAt STModel p) E.finish_read.symm
  rw [he]
  exact actualMetricConnectionAt H.g H.g_smooth H.lorentz p _ ((extChartAt STModel p).map_source hp)

/-- Differentiate true normality in an arbitrary ambient chart. The
terminal index relation is thus a consequence, not a boundary assumption. -/
theorem shape_of_normal {p : M} (hp : H.coverPoint x0 E.finish ∈ (extChartAt STModel p).source)
    {k P : SpaceTimeModel} {q : ℝ → SpaceModel} {K : ℝ → SpaceTimeModel}
    {v : SpaceModel} {d : SpaceTimeModel}
    (hv : inner ℝ E.final.val v = 0) (h₀ : q 0 = R • E.final.val) (hq : HasDerivAt q v 0)
    (hm : ∀ᶠ s in 𝓝 (0:ℝ), ‖q s‖ = R)
    (hk : K 0 = E.writeAt p k) (hK : HasDerivAt K d 0)
    (hd : d + chartGamma (coordTensor H.g p) (E.readMap p (R • E.final.val))
      (E.writeAt p (E.spatial v)) (E.writeAt p k) = E.writeAt p P)
    (hn : ∀ᶠ s in 𝓝 (0:ℝ), ∀ w, inner ℝ (q s) w = 0 →
      chartB (coordTensor H.g p) (E.readMap p (q s)) (K s) (fderiv ℝ (E.readMap p) (q s) w) = 0) :
    E.EndShape k (E.spatial v) P := by
  let F := E.readMap p
  let z := F (R • E.final.val)
  let B := chartB (coordTensor H.g p) z
  let A := roundForm (coordTensor H.g p) F R E.final.val
  let l := E.writeAt p k
  have hg := E.metric_at p hp
  have hf := E.map_smooth hp
  have hu (u : SpaceModel) (ht : inner ℝ E.final.val u = 0) :
      E.endMetric P (E.spatial u) + B l (A v u) = 0 := by
    have he := normal_round_derivative (H.actualSphereRadius_pos hR) h₀ hq hm hf hg hK hn u ht
    dsimp only at he
    rw [hk,(E.round_read hp v).1,hd,(E.round_read hp u).1,E.round_pair hp] at he
    exact he
  have ha (u : SpaceModel) : E.endMetric k (E.endAcc u) = B l (A u u) := by
    rw [← E.round_pair hp,← (E.round_read hp u).2]
  refine ⟨v,hv,rfl,fun w hw => ?_⟩
  have hsub : A (w-v) (w-v) = A w w - A v w - A v w + A v v :=
    round_difference hf hg v w
  rw [ha,ha,hsub,map_add,map_sub,map_sub,jacobiEnd]
  linarith only [hu w hw,hu v hv]

end ActualSphereRay
end
end ClassificationInput
end EMClassification
#print axioms EMClassification.round_difference
#print axioms EMClassification.sphere_projected_vector
#print axioms EMClassification.orthogonal_pair_jet
#print axioms EMClassification.tangent_round_jet
#print axioms EMClassification.normal_round_derivative
#print axioms EMClassification.roundJet
#print axioms EMClassification.ClassificationInput.ActualSphereRay.finish_read
#print axioms EMClassification.ClassificationInput.ActualSphereRay.map_smooth
#print axioms EMClassification.ClassificationInput.ActualSphereRay.round_read
#print axioms EMClassification.ClassificationInput.ActualSphereRay.round_pair
#print axioms EMClassification.ClassificationInput.ActualSphereRay.metric_at
#print axioms EMClassification.ClassificationInput.ActualSphereRay.shape_of_normal
