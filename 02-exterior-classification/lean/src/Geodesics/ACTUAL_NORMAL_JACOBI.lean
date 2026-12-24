import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Comp
import GEODESIC_ACTUAL_NORMAL_RADIAL_R2

open Set Filter
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def radialVariation (e : E → F) (v w : E) (t : ℝ) :=
  fderiv ℝ e (t • v) (t • w)

def radialMixed (e : E → F) (v w : E) (t : ℝ) :=
  fderiv ℝ (fderiv ℝ e) (t • v) v (t • w) + fderiv ℝ e (t • v) w

/-- A single explicit mixed derivative. The first two lines will be
read on geodesics with varied input velocity, the last along time. -/
theorem radial_mixed_derivative (e : E → F) (v w : E) (t : ℝ)
    (he : ContDiffAt ℝ (1+1) e (t • v)) :
    HasDerivAt (fun s : ℝ => e (t • (v + s • w))) (radialVariation e v w t) 0 ∧
    HasDerivAt (fun s : ℝ => fderiv ℝ e (t • (v + s • w)) (v + s • w))
      (radialMixed e v w t) 0 ∧
    HasDerivAt (radialVariation e v w) (radialMixed e v w t) t := by
  have hd := (he.differentiableAt (by decide)).hasFDerivAt
  have hd' := (he.fderiv_right_succ.differentiableAt (by decide)).hasFDerivAt
  have hv (a : E) (r : ℝ) : HasDerivAt (fun u : ℝ => u • a) a r := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id r).smul_const a
  have ha : HasDerivAt (fun s : ℝ => v + s • w) w 0 := (hv w 0).const_add v
  let L := t • ContinuousLinearMap.id ℝ E
  have hb : HasDerivAt (fun s : ℝ => t • (v + s • w)) (t • w) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 ha
  have h0 : t • v = t • (v + (0 : ℝ) • w) := by simp
  refine ⟨hd.comp_hasDerivAt_of_eq 0 hb h0,?_,?_⟩
  · have h := (hd'.comp_hasDerivAt_of_eq 0 hb h0).clm_apply ha
    have hsym := he.isSymmSndFDerivAt (by simp; decide)
    simpa only [Function.comp_apply,zero_smul,add_zero,hsym (t • w) v,radialMixed] using h
  · exact (hd'.comp_hasDerivAt_of_eq t (hv v t) rfl).clm_apply (hv w t)

end
end EMClassification

open Set Filter
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}

namespace ActualChartIVP
variable (A : ActualChartIVP G O z)

def endpoint (x v : SpaceTimeModel) := A.exp (x,v)

def Jacobi (x v w : SpaceTimeModel) : ℝ → SpaceTimeModel :=
  radialVariation (A.endpoint x) v w

def JacobiDot (x v w : SpaceTimeModel) : ℝ → SpaceTimeModel :=
  radialMixed (A.endpoint x) v w

theorem Jacobi_zero (x v w : SpaceTimeModel) : A.Jacobi x v w 0 = 0 := by
  simp [Jacobi,radialVariation]

theorem Jacobi_one (x v w : SpaceTimeModel) :
    A.Jacobi x v w 1 = fderiv ℝ (A.endpoint x) v w := by
  simp [Jacobi,radialVariation]

end ActualChartIVP

namespace ActualNormalBox
variable {A : ActualChartIVP G O z} (B : ActualNormalBox A)
    {x v : SpaceTimeModel}

/-- Equality of the mixed derivatives for the genuine two-parameter
family, including the time endpoints. No auxiliary Jacobi equation
or parallel frame is postulated. -/
theorem mixed_jet (hG : RegularSpray G O) (hx : x ∈ Metric.ball z B.r)
    (hv : ‖v‖ < B.δ) (w : SpaceTimeModel) (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
    HasDerivAt (fun s : ℝ => (A.unitArc (x,v + s • w) t).1) (A.Jacobi x v w t) 0 ∧
    HasDerivAt (fun s : ℝ => (A.unitArc (x,v + s • w) t).2) (A.JacobiDot x v w t) 0 ∧
    HasDerivAt (A.Jacobi x v w) (A.JacobiDot x v w t) t := by
  have hreg : ContDiffAt ℝ (1+1) (A.endpoint x) (t • v) :=
    A.exp_regular (B.radial_domain hx hv (abs_le.mpr ht))
  obtain ⟨h1,h2,h3⟩ := radial_mixed_derivative (A.endpoint x) v w t hreg
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, ‖v + s • w‖ < B.δ := by
    have hcont : Continuous (fun s : ℝ => ‖v + s • w‖) :=
      (continuous_const.add (continuous_id.smul continuous_const)).norm
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hv))
  refine ⟨h1.congr_of_eventuallyEq ?_,h2.congr_of_eventuallyEq ?_,h3⟩
  · filter_upwards [hnear] with s hs
    exact (B.radial_path hG hx hs t ht).symm
  · filter_upwards [hnear] with s hs
    exact (B.radial_deriv hG hx hs t ht).symm

end ActualNormalBox
end
end EMClassification
#print axioms EMClassification.radial_mixed_derivative
#print axioms EMClassification.ActualChartIVP.Jacobi_zero
#print axioms EMClassification.ActualChartIVP.Jacobi_one
#print axioms EMClassification.ActualNormalBox.mixed_jet
