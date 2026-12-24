import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6
import Mathlib.Analysis.Calculus.Deriv.Inv
import GEODESIC_ACTUAL_SPHERE_NORMAL_R2
import GEODESIC_ACTUAL_WRITTEN_ISOMETRY

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Second-order parameter jet, with actual derivatives in a
neighborhood. The last coefficient is the second derivative, not
the coefficient of the quadratic monomial. -/
structure ActualJet2 (c : ℝ → E) (t : ℝ) (v a : E) : Prop where
  first : HasDerivAt c v t
  near : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ c s
  second : HasDerivAt (deriv c) a t

namespace ActualJet2
variable {c d : ℝ → E} {v w a b : E} {t : ℝ}

theorem comp (h : ActualJet2 c t v a) {f : E → F} (hf : ContDiffAt ℝ (1+1) f (c t)) :
    ActualJet2 (f ∘ c) t (fderiv ℝ f (c t) v)
      (fderiv ℝ (fderiv ℝ f) (c t) v v + fderiv ℝ f (c t) a) := by
  have hnear := h.first.continuousAt.eventually (hf.eventually (by decide))
  refine ⟨(hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t h.first,?_,?_⟩
  · filter_upwards [hnear,h.near] with s hs hc
    exact (hs.differentiableAt (by decide)).comp s hc
  have hd := (hf.fderiv_right_succ.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t h.first
  have hh := hd.clm_apply h.second
  rw [h.first.deriv] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [hnear,h.near] with s hs hc
  exact ((hs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s hc.hasDerivAt).deriv

theorem add (h : ActualJet2 c t v a) (g : ActualJet2 d t w b) :
    ActualJet2 (c + d) t (v+w) (a+b) := by
  refine ⟨h.first.add g.first,?_,(h.second.add g.second).congr_of_eventuallyEq ?_⟩
  · exact (h.near.and g.near).mono fun _ hs => hs.1.add hs.2
  exact (h.near.and g.near).mono fun _ hs => (hs.1.hasDerivAt.add hs.2.hasDerivAt).deriv

theorem smul {r : ℝ → ℝ} {p q : ℝ} (g : ActualJet2 r t p q) (h : ActualJet2 c t v a) :
    ActualJet2 (r • c) t (r t • v + p • c t)
      ((r t • a + p • v) + (p • v + q • c t)) := by
  refine ⟨g.first.smul h.first,(g.near.and h.near).mono (fun _ hs => hs.1.smul hs.2),?_⟩
  have hh := (g.first.smul h.second).add (g.second.smul h.first)
  rw [h.first.deriv,g.first.deriv] at hh
  apply hh.congr_of_eventuallyEq
  exact (g.near.and h.near).mono fun _ hs => deriv_smul hs.1 hs.2

theorem inv_stationary {r : ℝ → ℝ} {q : ℝ} (h : ActualJet2 r t 0 q) (he : r t = 1) :
    ActualJet2 (r⁻¹) t 0 (-q) := by
  have hx : r t ≠ 0 := he.trans_ne one_ne_zero
  have hu := h.first.continuousAt.eventually (isOpen_ne_fun continuous_id continuous_const |>.eventually_mem hx)
  refine ⟨by simpa using h.first.inv hx,?_,?_⟩
  · exact (h.near.and hu).mono fun _ hs => hs.1.inv hs.2
  have hd := (h.second.neg.div (h.first.pow 2) (pow_ne_zero 2 hx))
  have hh : HasDerivAt (fun s => -deriv r s / r s ^ 2) (-q) t := by
    simp [he,h.first.deriv] at hd;exact hd
  apply hh.congr_of_eventuallyEq
  exact (h.near.and hu).mono fun _ hs => (hs.1.hasDerivAt.inv hs.2).deriv

theorem affine (x v : E) (t : ℝ) : ActualJet2 (fun s : ℝ => x + s • v) t v 0 := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => x + r • v) v s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add x
  exact ⟨hd t,Eventually.of_forall fun s => (hd s).differentiableAt,
    (hasDerivAt_const t v).congr_of_eventuallyEq (Eventually.of_forall fun s => (hd s).deriv)⟩

theorem quadratic (x v : E) : ActualJet2 (fun s : ℝ => x + s^2 • v) 0 0 ((2:ℝ) • v) := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => x + r^2 • v) ((2*s) • v) s := by
    simpa using (((hasDerivAt_id' s).pow 2).smul_const v).const_add x
  refine ⟨by simpa using hd 0,Eventually.of_forall fun s => (hd s).differentiableAt,?_⟩
  have h : HasDerivAt (fun r : ℝ => (2*r) • v) ((2:ℝ) • v) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul 2).smul_const v
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => (hd s).deriv)

end ActualJet2
end
end EMClassification

open Set Function Filter
open scoped Topology
namespace EMClassification
noncomputable section

theorem ActualJet2.const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ → E} {t : ℝ} {v a : E} (h : ActualJet2 c t v a) (r : ℝ) :
    ActualJet2 (fun s => r • c s) t (r • v) (r • a) := by
  let L := r • ContinuousLinearMap.id ℝ E
  refine ⟨L.hasFDerivAt.comp_hasDerivAt _ h.first,?_,?_⟩
  · exact h.near.mono fun s hs => L.differentiableAt.comp s hs
  exact (L.hasFDerivAt.comp_hasDerivAt _ h.second).congr_of_eventuallyEq
    (h.near.mono fun s hs => (L.hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt).deriv)

theorem actualSphereJet_second (a : ActualEndUnitSphere) (v : SpaceModel) :
    ActualJet2 (actualSphereJet a v) 0 v (-(‖v‖^2) • a.val) := by
  let c := ‖v‖^2 / 4
  let q : ℝ → ℝ := fun t => 1 + t^2 • c
  let p : ℝ → SpaceModel := fun t => (a.val + t^2 • (-c • a.val)) + (0 + t • v)
  have hq : ActualJet2 q 0 0 ((2:ℝ) • c) := ActualJet2.quadratic 1 c
  have hp : ActualJet2 p 0 (0+v) ((2:ℝ) • (-c • a.val) + 0) :=
    (ActualJet2.quadratic a.val (-c • a.val)).add (ActualJet2.affine 0 v 0)
  have hq0 : q 0 = 1 := by simp [q]
  have hp0 : p 0 = a.val := by simp [p]
  have h := (hq.inv_stationary hq0).smul hp
  have he : q⁻¹ • p = actualSphereJet a v := by
    funext t
    have h1 : t^2 * c = ‖v‖^2 * t^2 / 4 := by dsimp [c];ring
    have h2 : a.val + t^2 • (-c • a.val) = (1 - ‖v‖^2 * t^2 / 4) • a.val := by
      rw [smul_smul,mul_neg,h1,sub_smul,one_smul,neg_smul,sub_eq_add_neg]
    change (1 + t^2 * c)⁻¹ • ((a.val + t^2 • (-c • a.val)) + (0 + t • v)) = _
    rw [h1,h2,zero_add]
    rfl
  rw [he] at h
  simp only [Pi.inv_apply,hq0,hp0,inv_one,zero_add,zero_smul,one_smul,add_zero,smul_smul,
    smul_eq_mul,one_mul,← add_smul] at h
  rw [show (2:ℝ) * -c + -(2*c) = -(‖v‖^2) by dsimp [c];ring] at h
  exact h

def sphereMotion (R : ℝ) (a : ActualEndUnitSphere) (v : SpaceModel) (s : ℝ) : SpaceModel :=
  R • actualSphereJet a (R⁻¹ • v) s

theorem sphereMotion_zero (R : ℝ) (a : ActualEndUnitSphere) (v : SpaceModel) :
    sphereMotion R a v 0 = R • a.val := by rw [sphereMotion,actualSphereJet_zero]

theorem sphereMotion_twoJet {R : ℝ} (hR : 0 < R) (a : ActualEndUnitSphere) (v : SpaceModel) :
    ActualJet2 (sphereMotion R a v) 0 v (-(‖v‖^2/R) • a.val) := by
  have h := (actualSphereJet_second a (R⁻¹ • v)).const_smul R
  rw [smul_inv_smul₀ hR.ne',smul_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)] at h
  rw [show R * -((R⁻¹ * ‖v‖)^2) = -(‖v‖^2/R) by field_simp] at h
  exact h

end
end EMClassification

open Set Function Filter
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

def jetAcceleration (G : Cov2) (x v a : SpaceTimeModel) : SpaceTimeModel :=
  a - (geodesicField G (x,v)).2

theorem jetAcceleration_comp {G : Cov2} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : E → SpaceTimeModel) (x v a : E) :
    jetAcceleration G (j x) (fderiv ℝ j x v)
      (fderiv ℝ (fderiv ℝ j) x v v + fderiv ℝ j x a) =
      immersionA G j x v + fderiv ℝ j x a := by
  rw [jetAcceleration,immersionA]
  abel

theorem WrittenIsometryAt.acceleration_pair {G H : Cov2} {f : SpaceTimeModel → SpaceTimeModel}
    {x : SpaceTimeModel} (F : WrittenIsometryAt G H f x)
    (hg : MetricJetAt G x) (hd : (G x).det ≠ 0)
    (hh : MetricJetAt H (f x)) (he : (H (f x)).det ≠ 0)
    (hs : ∀ u v, chartB H (f x) u v = chartB H (f x) v u)
    (w v a : SpaceTimeModel) :
    chartB H (f x) (fderiv ℝ f x w) (jetAcceleration H (f x) (fderiv ℝ f x v)
      (fderiv ℝ (fderiv ℝ f) x v v + fderiv ℝ f x a)) =
    chartB G x w (jetAcceleration G x v a) := by
  rw [jetAcceleration_comp,map_add,F.spray_pair hg hd hh he hs,F.pair,jetAcceleration,map_sub]
  ring

theorem ActualJet2.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c d : ℝ → E} {v a : E} {t : ℝ}
    (h : ActualJet2 c t v a) (e : d =ᶠ[𝓝 t] c) : ActualJet2 d t v a := by
  refine ⟨h.first.congr_of_eventuallyEq e,?_,h.second.congr_of_eventuallyEq ?_⟩
  · exact (h.near.and e.eventuallyEq_nhds).mono fun _ hu => hu.1.congr_of_eventuallyEq hu.2
  exact e.deriv

end
end EMClassification
#print axioms EMClassification.ActualJet2.comp
#print axioms EMClassification.ActualJet2.add
#print axioms EMClassification.ActualJet2.smul
#print axioms EMClassification.ActualJet2.inv_stationary
#print axioms EMClassification.ActualJet2.affine
#print axioms EMClassification.ActualJet2.quadratic
#print axioms EMClassification.ActualJet2.const_smul
#print axioms EMClassification.actualSphereJet_second
#print axioms EMClassification.sphereMotion_zero
#print axioms EMClassification.sphereMotion_twoJet
#print axioms EMClassification.jetAcceleration_comp
#print axioms EMClassification.WrittenIsometryAt.acceleration_pair
#print axioms EMClassification.ActualJet2.congr
