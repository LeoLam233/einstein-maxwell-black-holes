import Unique
import Mathlib.Tactic.FieldSimp

/- An invariant recovery of the KN spin from the physical stationary norm.
No integration, choice of axial coordinate, or identification of the edge
as an ambient boundary is used here. -/
namespace EMClassification.C30RAudit
open Set Filter KNParameters
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def stationaryValues (H : ClassificationInput (M:=M) (S:=S)) (scale : ℝ) : Set ℝ :=
  (fun x => H.g x (scale • H.T x) (scale • H.T x)) '' H.outside

def spinBound (p : KNParameters) := p.spin^2 / p.outerRadius^2

theorem horizon_algebra (p : KNParameters) :
    0 < p.outerRadius ∧ p.delta p.outerRadius = 0 ∧
    ∀ r, p.outerRadius < r → 0 < p.delta r := by
  have hp := p.mass_pos
  have hd : 0 ≤ p.mass^2-p.spin^2-p.qsq := by
    unfold qsq
    linarith [p.discriminant_nonneg]
  have hs := Real.sq_sqrt hd
  have hR : p.mass ≤ p.outerRadius := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have eq : p.delta p.outerRadius = 0 := by
    unfold delta outerRadius
    nlinarith only [hs]
  refine ⟨lt_of_lt_of_le hp hR,eq,?_⟩
  intro r hr
  unfold delta at eq ⊢
  nlinarith only [eq, mul_pos (sub_pos.mpr hr)
    (show 0 < r+p.outerRadius-2*p.mass by linarith)]

lemma stationarySlot (p : KNParameters) (z : p.Point) :
    p.metric z (1,0,0) (1,0,0) =
    (p.spin^2*(1-(z.2.2.val 2)^2) - p.delta z.2.1.val)/p.sigma z.2.1.val z.2.2.val := by
  simp [metric, spatialDot, axisForm]

lemma upper (p : KNParameters) (z : p.Point) :
    p.metric z (1,0,0) (1,0,0) ≤ spinBound p := by
  obtain ⟨hp,_,hd⟩ := horizon_algebra p
  have hr := z.2.1.property
  have hs : p.outerRadius^2 ≤ p.sigma z.2.1.val z.2.2.val := by
    unfold sigma
    exact (sq_le_sq₀ hp.le (hp.trans hr).le).mpr hr.le |>.trans
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [stationarySlot]
  refine le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg p.spin) (sq_pos_of_pos hp) hs)
  exact div_le_div_of_nonneg_right (by
    nlinarith only [hd _ hr, mul_nonneg (sq_nonneg p.spin) (sq_nonneg (z.2.2.val 2))])
    ((sq_pos_of_pos hp).le.trans hs)

def equator : KNsky := by
  refine ⟨EuclideanSpace.single (0:Fin 3) (1:ℝ),?_⟩
  rw [Metric.mem_sphere,dist_zero_right]
  simp

theorem stationary_norm_lub (H : ClassificationInput (M:=M) (S:=S))
    {p : KNParameters} {scale θ : ℝ} (matchp : MatchesElectricKNAt H p scale θ) :
    IsLUB (stationaryValues H scale) (spinBound p) := by
  obtain ⟨_,_,f,h,maph,_,right,_,_,fields⟩ := matchp
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨hfx,T,g,_⟩ := fields x hx
    change H.g x (scale • H.T x) (scale • H.T x) ≤ spinBound p
    rw [g,T]
    exact upper p (KNchartPoint p hfx)
  · intro b hb
    obtain ⟨hp,heq,_⟩ := horizon_algebra p
    let F := fun r : ℝ => (p.spin^2 - p.delta r) / r^2
    have c : ContinuousAt F p.outerRadius := by
      unfold F delta
      fun_prop (disch := positivity)
    have eq : F p.outerRadius = spinBound p := by simp [F,spinBound,heq]
    rw [←eq]
    refine le_of_tendsto (c.continuousWithinAt (s := Ioi p.outerRadius)) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    let y : KNCarrier := (0,r,equator)
    have hy : y ∈ KNregion p := hr
    obtain ⟨hfy,T,g,_⟩ := fields (h y) (maph hy)
    have value := hb (show H.g (h y) (scale • H.T (h y)) (scale • H.T (h y)) ∈
        stationaryValues H scale from ⟨_,maph hy,rfl⟩)
    rw [g,T,stationarySlot] at value
    have n : equator.val 2 = 0 := by simp [equator]
    simpa only [KNchartPoint, right hy,sigma,y,n,zero_pow (by decide : 2≠0),
      sub_zero,mul_one,mul_zero,add_zero,F] using value

lemma spinBound_injective_on_parameters {p q : KNParameters} (hm : p.mass=q.mass)
    (hc : p.qsq=q.qsq) (hb : spinBound p=spinBound q) : p.spin=q.spin := by
  have strict (a b : KNParameters) (h : a.spin < b.spin)
      (hm' : a.mass=b.mass) (hc' : a.qsq=b.qsq) : spinBound a < spinBound b := by
    have he := (sq_lt_sq₀ a.spin_nonneg b.spin_nonneg).mpr h
    have hr : b.outerRadius ≤ a.outerRadius := by
      unfold outerRadius
      rw [hm',hc']
      exact add_le_add le_rfl (Real.sqrt_le_sqrt (by linarith only [he]))
    have hp := (horizon_algebra b).1
    unfold spinBound
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hp)
      ((sq_le_sq₀ hp.le (horizon_algebra a).1.le).mpr hr))
      (div_lt_div_of_pos_right he (sq_pos_of_pos hp))
  exact le_antisymm (le_of_not_gt (fun h => hb.not_gt (strict q p h hm.symm hc.symm)))
    (le_of_not_gt (fun h => hb.not_lt (strict p q h hm hc)))

theorem unique_KN_spin_for_mass_and_qsq (H : ClassificationInput (M:=M) (S:=S))
    {p q : KNParameters} {a b α β : ℝ}
    (p₁ : MatchesElectricKNAt H p a α) (q₁ : MatchesElectricKNAt H q b β)
    (hm : p.mass=q.mass) (hc : p.qsq=q.qsq) :
    p.spin=q.spin ∧ p.angularMomentum=q.angularMomentum := by
  have hscale := (unique_scale H).unique p₁.2.1 q₁.2.1
  subst b
  have h := spinBound_injective_on_parameters hm hc
    ((stationary_norm_lub H p₁).unique (stationary_norm_lub H q₁))
  exact ⟨h,by rw [angularMomentum,angularMomentum,h,hm]⟩

#print axioms stationary_norm_lub
#print axioms unique_KN_spin_for_mass_and_qsq
end
end EMClassification.C30RAudit
