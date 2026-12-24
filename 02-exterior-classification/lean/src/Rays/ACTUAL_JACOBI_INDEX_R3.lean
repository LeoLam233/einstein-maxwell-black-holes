import RAY_ACTUAL_TIDAL_SYMMETRY
import RAY_ACTUAL_SCREEN_TEST

open Set Function Filter
open scoped Topology
namespace EMClassification

def jacobiEnd (B : ChartBilinear) (E J d : SpaceTimeModel) : ℝ :=
  2 * B d E - B d J

theorem jacobiEnd_jet (m : ℝ → ChartBilinear) (u j d : ℝ → SpaceTimeModel) {a b c t : ℝ}
    (ha : HasDerivAt (fun s => m s (d s) (u s)) a t)
    (hb : HasDerivAt (fun s => m s (d s) (j s)) b t) (he : c = 2*a-b) :
    HasDerivAt (fun s => jacobiEnd (m s) (u s) (j s) (d s)) c t := by
  rw [he]
  exact (ha.const_mul (2:ℝ)).sub hb

theorem MetricConnectionAt.index_difference {G : Cov2} {x : SpaceTimeModel}
    (h : MetricConnectionAt G x) (hn : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y)
    (k E J d : SpaceTimeModel) (r : ℝ)
    (hk : chartB G x k k = 0) (hd : chartB G x d k = 0) :
    tidal G x k (E-J) - chartB G x (r • k - d) (r • k - d) - tidal G x k E =
      2 * (chartB G x (-chartR G x J k k) E + chartB G x d (r • k)) -
        (chartB G x (-chartR G x J k k) J + chartB G x d d) := by
  have hr : chartR G x (E-J) k k = chartR G x E k k - chartR G x J k k :=
    map_sub (chartR_first G x k k) E J
  have hkd : chartB G x k d = 0 := (h.symm k d).trans hd
  simp only [tidal,hr,map_sub,sub_apply,map_smul,smul_apply,map_neg,neg_apply,
    hk,hd,hkd,sub_zero,smul_zero,h.symm (chartR G x J k k) E,h.symm (chartR G x J k k) J]
  linarith only [h.tidal_symm hn k J E]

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


structure Jacobi (X Y P Q : SpaceTimeModel) (j d : ℝ → SpaceTimeModel) : Prop where
  test : L.ScreenTest X Y j
  start : d 0 = L.srcWrite P
  stop : d 1 = L.dstWrite Q
  first : ∀ t ∈ Icc (0:ℝ) 1, CovDerivAt L.D.G L.arc j (d t) t
  second : ∀ t ∈ Icc (0:ℝ) 1,
    CovDerivAt L.D.G L.arc d (-chartR L.D.G (L.path t) (j t) (L.vel t) (L.vel t)) t

variable {L} {X Y A B P Q : SpaceTimeModel} {u j d : ℝ → SpaceTimeModel}

theorem ScreenTest.sub (h : L.ScreenTest X Y u) (h' : L.ScreenTest A B j) :
    L.ScreenTest (X-A) (Y-B) (u-j) := by
  refine ⟨?_,?_,fun t ht => ?_,h.c1.sub h'.c1⟩
  · rw [Pi.sub_apply,h.initial,h'.initial,map_sub]
  · rw [Pi.sub_apply,h.terminal,h'.terminal,map_sub]
  · rw [Pi.sub_apply,map_sub,h.perp t ht,h'.perp t ht,sub_zero]

theorem Dfield_of_cov {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {v : SpaceTimeModel}
    (h : CovDerivAt L.D.G L.arc j v t) : L.Dfield j t = v := by
  unfold CovDerivAt at h
  rw [Dfield,(L.connection_near t ht).self_of_nhds.torsion (j t) _,h.deriv]
  exact sub_add_cancel _ _

theorem Jacobi.perp_d (h : L.Jacobi X Y P Q j d) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    L.bm t (d t) (L.vel t) = 0 := by
  rw [← Dfield_of_cov ht (h.first t ht)]
  exact h.test.zero_slot t ht

set_option maxRecDepth 3200 in
set_option maxHeartbeats 500000 in
theorem Jacobi.rate (h : L.Jacobi A B P Q j d) (hu : L.Trial X Y u)
    (hn : L.world = 0) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s => jacobiEnd (L.bm s) (u s) (j s) (d s))
      (L.netRate (u-j) t - L.tide u t) t := by
  obtain ⟨r,hr⟩ := hu.deriv
  have h₁ := L.arc_true.cov_pairing L.D.cone.metric (coordTensor_symm H.g H.lorentz _)
    ht (h.second t ht) (hr t ht)
  have h₂ := L.arc_true.cov_pairing L.D.cone.metric (coordTensor_symm H.g H.lorentz _)
    ht (h.second t ht) (h.first t ht)
  have hd : L.Dfield (u-j) t = r • L.vel t - d t := by
    have he : L.Dfield (u-j) t = L.Dfield u t - L.Dfield j t := by
      unfold Dfield
      rw [deriv_sub (hu.c1.diff t ht) (h.test.c1.diff t ht),Pi.sub_apply,map_sub,sub_apply]
      abel
    rw [he,Dfield_of_cov ht (hr t ht),Dfield_of_cov ht (h.first t ht)]
  have hg := L.connection_near t ht
  refine jacobiEnd_jet L.bm u j d h₁ h₂ ?_
  rw [netRate,hd,tide,tide,Pi.sub_apply]
  rw [bm,hg.self_of_nhds.index_difference hg _ _ _ _ r (L.arc_null hn t ht) (h.perp_d t ht)]


/-- C30R index cancellation with a moving Jacobi field. These are the
two mixed terms and the Jacobi self-pairing in one integration by parts.
The physical endpoints are retained, so the identity telescopes across
overlapping coordinate systems. -/
theorem Jacobi.net_eq (h : L.Jacobi A B P Q j d) (hu : L.Trial X Y u) (hn : L.world = 0) :
    L.net (u-j) = L.gain u + jacobiEnd (H.g (H.coverPoint x0 y)) Y B Q -
      jacobiEnd (H.g (H.coverPoint x0 x)) X A P := by
  have ha := (hu.asTest.sub h.test).net_cont.intervalIntegrable_of_Icc zero_le_one
    (μ:=MeasureTheory.volume)
  have hb := hu.tide_cont.intervalIntegrable_of_Icc zero_le_one (μ:=MeasureTheory.volume)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun s => jacobiEnd (L.bm s) (u s) (j s) (d s))
    (f':=fun t => L.netRate (u-j) t - L.tide u t)
    (fun t ht => h.rate hu hn t (by rwa [uIcc_of_le zero_le_one] at ht)) (ha.sub hb)
  rw [intervalIntegral.integral_sub ha hb,hu.initial,hu.terminal,
    h.test.initial,h.test.terminal,h.start,h.stop] at he
  simp only [jacobiEnd,L.src_pair,L.dst_pair] at he
  have ht (a b c d : ℝ) (h : a-b = c-d) : a = b+c-d := by linarith
  exact ht _ _ _ _ he

end NormalLeg
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.jacobiEnd_jet
#print axioms EMClassification.MetricConnectionAt.index_difference
#print axioms EMClassification.ClassificationInput.NormalLeg.ScreenTest.sub
#print axioms EMClassification.ClassificationInput.NormalLeg.Dfield_of_cov
#print axioms EMClassification.ClassificationInput.NormalLeg.Jacobi.perp_d
#print axioms EMClassification.ClassificationInput.NormalLeg.Jacobi.rate
#print axioms EMClassification.ClassificationInput.NormalLeg.Jacobi.net_eq
