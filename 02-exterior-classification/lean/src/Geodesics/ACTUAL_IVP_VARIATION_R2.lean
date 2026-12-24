import GEODESIC_ACTUAL_CHART_IVP
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add

open Set Filter
open scoped Topology ContDiff
namespace EMClassification
open GeodesicPath
noncomputable section
namespace ActualChartIVP
variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel} (A : ActualChartIVP G O z)

/-- Exact derivative of the original spray at zero velocity. Split the
two input directions, so no derivative of the Christoffel symbols is
required even at this step. -/
theorem phase_jet_rest (w : GeodesicState) :
    fderiv ℝ A.f (z,0) w = (w.2,0) := by
  let P : GeodesicState := (z,0)
  let D := fderiv ℝ A.f P
  have hd : HasFDerivAt A.f D P :=
    (A.smooth.differentiable (by decide) P).hasFDerivAt
  let l (t : ℝ) : GeodesicState := (z + t • w.1,0)
  let r (t : ℝ) : GeodesicState := (z,t • w.2)
  have hl : HasDerivAt l (w.1,0) 0 := by
    simpa only [l,id_eq,one_smul] using
      (((hasDerivAt_id (0:ℝ)).smul_const w.1).const_add z).prodMk
        (hasDerivAt_const (0:ℝ) (0 : SpaceTimeModel))
  have hr : HasDerivAt r (0,w.2) 0 := by
    simpa only [r,id_eq,one_smul] using
      (hasDerivAt_const (0:ℝ) z).prodMk ((hasDerivAt_id (0:ℝ)).smul_const w.2)
  have hl0 : P = l 0 := by simp [P,l]
  have hr0 : P = r 0 := by simp [P,r]
  have hleft : D (w.1,0) = 0 := by
    apply (hd.comp_hasDerivAt_of_eq 0 hl hl0).unique
    apply (hasDerivAt_const (0:ℝ) (0 : GeodesicState)).congr_of_eventuallyEq
    have ht : Tendsto l (𝓝 0) (𝓝 P) := hl0.symm ▸ hl.continuousAt
    filter_upwards [ht.eventually A.germ] with t h
    exact h.trans (geodesicField_zero G (z + t • w.1))
  have hright : D (0,w.2) = (w.2,0) := by
    let B := (geodesicField G (z,w.2)).2
    have hj : HasDerivAt (fun t : ℝ => (t • w.2,(t*t) • B)) (w.2,0) 0 := by
      have hi := hasDerivAt_id (0:ℝ)
      simpa only [Pi.mul_apply,id_eq,one_smul,zero_mul,mul_zero,add_zero,zero_smul] using
        (hi.smul_const w.2).prodMk ((hi.mul hi).smul_const B)
    apply (hd.comp_hasDerivAt_of_eq 0 hr hr0).unique
    apply hj.congr_of_eventuallyEq
    have ht : Tendsto r (𝓝 0) (𝓝 P) := hr0.symm ▸ hr.continuousAt
    filter_upwards [ht.eventually A.germ] with t h
    refine h.trans (Prod.ext rfl ?_)
    change (geodesicField G (z,t • w.2)).2 = (t*t) • B
    rw [geodesicField_rescale_second,pow_two]
  change D w = _
  calc
    D w = D ((w.1,0) + (0,w.2)) := by simp
    _ = _ := by rw [map_add,hleft,hright,zero_add]

/-- The true linearized Volterra equation, on the very same time box
and at every nearby initial datum, not only at the central solution. -/
theorem variation_integral {x : GeodesicState} (hx : x ∈ A.U) (w : GeodesicState) :
    ∃ V : C(TimeBox A.T,GeodesicState),
      (∀ s, V s = fderiv ℝ A.f (A.sol x s) (fderiv ℝ A.sol x w s)) ∧
      fderiv ℝ A.sol x w =
        ContinuousMap.const _ w + pathPrimitiveCLM A.T A.pos.le V := by
  let K : GeodesicState →L[ℝ] C(TimeBox A.T,GeodesicState) := constantPathCLM A.T
  let J : C(TimeBox A.T,GeodesicState) →L[ℝ] C(TimeBox A.T,GeodesicState) :=
    pathPrimitiveCLM A.T A.pos.le
  let S := (pathPostcompose A.f A.smooth.continuous :
    C(TimeBox A.T,GeodesicState) → C(TimeBox A.T,GeodesicState))
  obtain ⟨hd,_,hdf⟩ := contDiff_succ_iff_fderiv.mp A.smooth
  let D := pointwiseActionL (pathPostcompose (fderiv ℝ A.f) hdf.continuous (A.sol x))
  have hS : HasFDerivAt S D (A.sol x) :=
    pathPostcompose_hasFDerivAt_of_continuousDerivative A.f A.smooth.continuous hd hdf.continuous _
  let L := fderiv ℝ A.sol x
  have hL : HasFDerivAt A.sol L x :=
    ((A.regular x hx).differentiableAt (by decide)).hasFDerivAt
  have hs : HasFDerivAt A.sol (K + J.comp (D.comp L)) x := by
    apply (K.hasFDerivAt.add (J.hasFDerivAt.comp x (hS.comp x hL))).congr_of_eventuallyEq
    filter_upwards [A.isOpen.mem_nhds hx] with y hy
    exact A.integral y hy
  exact ⟨D (L w), fun _ => rfl,congrArg (fun T => T w) (hL.unique hs)⟩

theorem variation_rest (w : GeodesicState) (t : TimeBox A.T) :
    fderiv ℝ A.sol (z,0) w t = (w.1 + t.val • w.2,w.2) := by
  let W := fderiv ℝ A.sol (z,0) w
  obtain ⟨V,hV,hW⟩ := A.variation_integral A.mem w
  have he (s : TimeBox A.T) : V s = ((W s).2,0) := by
    rw [hV,A.rest,ContinuousMap.const_apply,A.phase_jet_rest]
  have hint (s : TimeBox A.T) :
      W s = w + ∫ r in (0:ℝ)..s.val, clampPath A.T A.pos.le V r :=
    congrArg (fun u : C(TimeBox A.T,GeodesicState) => u s) hW
  let L := ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel
  have hsnd (s : TimeBox A.T) : (W s).2 = w.2 := by
    change L (W s) = w.2
    rw [hint,map_add,← L.intervalIntegral_comp_comm
      ((clampPath_continuous A.T A.pos.le V).intervalIntegrable 0 s.val)]
    have hz : (fun r => L (clampPath A.T A.pos.le V r)) = fun _ : ℝ => (0 : SpaceTimeModel) := by
      funext r
      unfold clampPath
      rw [he]
      rfl
    rw [hz,intervalIntegral.integral_const,smul_zero,add_zero]
    rfl
  have hconst : clampPath A.T A.pos.le V = fun _ : ℝ => ((w.2,0) : GeodesicState) := by
    funext r
    unfold clampPath
    rw [he,hsnd]
  change W t = _
  rw [hint,hconst,intervalIntegral.integral_const,sub_zero]
  apply Prod.ext
  · rfl
  · change w.2 + t.val • (0 : SpaceTimeModel) = w.2
    rw [smul_zero,add_zero]

end ActualChartIVP
end
end EMClassification
#print axioms EMClassification.ActualChartIVP.phase_jet_rest
#print axioms EMClassification.ActualChartIVP.variation_integral
#print axioms EMClassification.ActualChartIVP.variation_rest
