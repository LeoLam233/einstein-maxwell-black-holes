import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_PRESERVATION

open Set Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

def horizonNullAuxiliarySpeedCorrection
    (G : Cov2) (A : SpaceTimeModel → ChartBilinear) (x v : SpaceTimeModel) : ℝ :=
  (A x (chartGamma G x v v) v - (fderiv ℝ A x v v v)/2)/(A x v v)

set_option maxHeartbeats 900000 in
theorem horizon_null_auxiliary_normalized_arc_speed_jet
    (G : Cov2) (A : SpaceTimeModel → ChartBilinear)
    (x v : ℝ → SpaceTimeModel) (t : ℝ)
    (hSym : ∀ u w, A (x t) u w = A (x t) w u)
    (hA : DifferentiableAt ℝ A (x t)) (hPos : 0 < A (x t) (v t) (v t))
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v
      (horizonNullAuxiliarySpeedCorrection G A (x t) (v t) • v t -
        chartGamma G (x t) (v t) (v t)) t) :
    HasDerivAt (fun s => A (x s) (v s) (v s)) 0 t := by
  let F := A (x t)
  let u := v t
  let Γ := chartGamma G (x t) u u
  let d := fderiv ℝ A (x t) u u u
  let c := horizonNullAuxiliarySpeedCorrection G A (x t) u
  let e := c • u-Γ
  let U := fderiv ℝ A (x t) u
  have hDA : HasFDerivAt A (fderiv ℝ A (x t)) (x t) := hA.hasFDerivAt
  have hL : HasDerivAt (A ∘ x) U t := by
    change HasDerivAt (A ∘ x) ((fderiv ℝ A (x t)) (v t)) t
    exact HasFDerivAt.comp_hasDerivAt (l := A) (f := x) t hDA hx
  have hE : HasDerivAt v e t := hv
  have hI : HasDerivAt (fun s => A (x s) (v s)) (U u + F e) t := hL.clm_apply hE
  have hRaw : HasDerivAt (fun s => A (x s) (v s) (v s)) ((U u+F e) u+F u e) t :=
    hI.clm_apply hE
  have h : HasDerivAt (fun s => A (x s) (v s) (v s)) (d+F e u+F u e) t := by
    simpa only [add_apply,d,U] using hRaw
  have he : d+F e u+F u e = 0 := by
    have hSwap : F u e = F e u := hSym u e
    rw [hSwap]
    have hC : c*(F u u) = F Γ u-d/2 :=
      (div_mul_cancel₀ (F Γ u-d/2) hPos.ne')
    simp only [e,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,hC]
    ring
  rwa [he] at h

theorem horizon_null_auxiliary_normalized_arc_lorentz_jet
    (G : Cov2) (A : SpaceTimeModel → ChartBilinear)
    (x v : ℝ → SpaceTimeModel) (t : ℝ)
    (hM : MetricConnectionAt G (x t))
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v
      (horizonNullAuxiliarySpeedCorrection G A (x t) (v t) • v t -
        chartGamma G (x t) (v t) (v t)) t) :
    HasDerivAt (fun s => chartB G (x s) (v s) (v s))
      ((2*horizonNullAuxiliarySpeedCorrection G A (x t) (v t)) *
        chartB G (x t) (v t) (v t)) t := by
  have h := hM.pair_deriv hx rfl hv hv
  simp only [sub_add_cancel,map_smul,smul_apply,smul_eq_mul] at h
  convert h using 1
  ring

end
end EMClassification
#print axioms EMClassification.horizon_null_auxiliary_normalized_arc_speed_jet
#print axioms EMClassification.horizon_null_auxiliary_normalized_arc_lorentz_jet