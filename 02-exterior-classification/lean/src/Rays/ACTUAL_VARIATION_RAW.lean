import GEODESIC_ACTUAL_JOINT_EXP_R2
import GEODESIC_ACTUAL_SPRAY_UNIQUENESS_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
open GeodesicPath
noncomputable section

theorem spray_scale_deriv {G : Cov2} {O : Set SpaceTimeModel} (hg : RegularSpray G O)
    {x : GeodesicState} (hx : x.1 ∈ O) (v : GeodesicState) (a : ℝ) :
    fderiv ℝ (geodesicField G) (geodesicStateScale a x) (geodesicStateScale a v) =
    geodesicStateScale a (a • fderiv ℝ (geodesicField G) x v) := by
  let c := fun s : ℝ => x + s • v
  have h0 : c 0 = x := by simp [c]
  have hc : HasDerivAt c v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  let L := geodesicStateScale a
  have hs : HasDerivAt (L ∘ c) (L v) 0 := L.hasFDerivAt.comp_hasDerivAt _ hc
  have h₁ := ((hg (L x) hx).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hs (congrArg L h0.symm)
  have h₂ := ((hg x hx).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc h0.symm
  apply h₁.unique
  apply (L.hasFDerivAt.comp_hasDerivAt 0 (h₂.const_smul a)).congr_of_eventuallyEq
  exact Eventually.of_forall fun s => geodesicField_stateScale G a (c s)

namespace ActualChartIVP
variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel} (A : ActualChartIVP G O z)

theorem raw_variation (hg : RegularSpray G O) {x : GeodesicState} (hx : x ∈ A.U)
    (w : GeodesicState) :
    ∃ W : ℝ → GeodesicState, ∀ t : TimeBox A.T,
      HasDerivAt W (fderiv ℝ (geodesicField G) (A.arc x t.val) (W t.val)) t.val ∧
      ∀ c : ℝ → GeodesicState, c 0 = x → HasDerivAt c w 0 →
        HasDerivAt (fun s => A.arc (c s) t.val) (W t.val) 0 := by
  obtain ⟨V,hV,hW⟩ := A.variation_integral hx w
  let W := fun t : ℝ => w + ∫ s in (0:ℝ)..t, clampPath A.T A.pos.le V s
  refine ⟨W,fun t => ?_⟩
  have he : W t.val = fderiv ℝ A.sol x w t :=
    (congrArg (fun u : C(TimeBox A.T,GeodesicState) => u t) hW).symm
  have hsol (c : ℝ → GeodesicState) (h₀ : c 0 = x) (hc : HasDerivAt c w 0) :
      HasDerivAt (fun s => A.sol (c s) t) (W t.val) 0 := by
    rw [he]
    exact (evaluatePathCLM t).hasFDerivAt.comp_hasDerivAt _ (((A.regular x hx).differentiableAt
      (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc h₀.symm)
  constructor
  · let c := fun s : ℝ => x + s • w
    have h₀ : c 0 = x := by simp [c]
    have hc : HasDerivAt c w 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x
    have hs := hsol c h₀ hc
    have hq : A.sol x t = A.sol (c 0) t := by rw [h₀]
    have h₁ := ((hg _ (A.chart x hx t)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hs hq
    have h₂ := (A.smooth.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hs hq
    have hd : fderiv ℝ (geodesicField G) (A.sol x t) (W t.val) = V t := by
      rw [hV,← he]
      apply h₁.unique
      apply h₂.congr_of_eventuallyEq
      have ht : Tendsto c (𝓝 0) (𝓝 x) := h₀ ▸ hc.continuousAt.tendsto
      filter_upwards [ht.eventually (A.isOpen.eventually_mem hx)] with s h
      exact (A.uncut _ h t).symm
    rw [A.arc_eq_sol hx,hd]
    have hv : clampPath A.T A.pos.le V t.val = V t := by
      change V (clampTime A.T A.pos.le t.val) = _
      rw [clampTime_eq_of_mem]
    rw [← hv]
    exact (pathPrimitive_hasDerivAt A.T A.pos.le V t.val).const_add w
  intro c h₀ hc
  apply (hsol c h₀ hc).congr_of_eventuallyEq
  have ht : Tendsto c (𝓝 0) (𝓝 x) := h₀ ▸ hc.continuousAt.tendsto
  filter_upwards [ht.eventually (A.isOpen.eventually_mem hx)] with s h
  exact A.arc_eq_sol h t

end ActualChartIVP
end
end EMClassification
#print axioms EMClassification.spray_scale_deriv
#print axioms EMClassification.ActualChartIVP.raw_variation
