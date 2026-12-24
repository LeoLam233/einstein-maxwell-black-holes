import NULL_AREA_PARAM_INTERVAL_R4
import NULL_AREA_MOVING_INTEGRAND_R2
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

def movingBoxPrimitive (W : ℝ × ℝ → ℝ) (l : ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ u in l..q.2, W (q.1,u)

theorem movingBoxPrimitive_unit (W : ℝ × ℝ → ℝ) (l : ℝ) (q : ℝ × ℝ) :
    movingBoxPrimitive W l q = ∫ z in (0:ℝ)..1, movingBoxIntegrand W l q z := by
  unfold movingBoxPrimitive movingBoxIntegrand
  rw [intervalIntegral.integral_const_mul]
  have h := intervalIntegral.smul_integral_comp_add_mul
    (a:=(0:ℝ)) (b:=1) (fun u => W (q.1,u)) (q.2-l) l
  simpa only [smul_eq_mul,mul_zero,add_zero,mul_one,show l+(q.2-l) = q.2 by ring] using h.symm

/-- The actual moving top edge in the signed horizontal flux.
The height itself need only have a derivative at this base point;
the smooth primitive is first differentiated on the ambient two
coordinates and then composed with the genuine graph. -/
theorem movingBoxPrimitive_graph_jet {W : ℝ × ℝ → ℝ} (hW : ContDiff ℝ 1 W)
    {l x v : ℝ} {b : ℝ → ℝ} (hb : HasDerivAt b v x) :
    HasDerivAt (fun y => movingBoxPrimitive W l (y,b y))
      ((∫ u in l..b x, fderiv ℝ W (x,u) (1,0)) + v * W (x,b x)) x := by
  let P : ℝ × ℝ := (x,b x)
  let c := b x-l
  let F : (ℝ × ℝ) × ℝ → ℝ := fun q => movingBoxIntegrand W l q.1 q.2
  have hF : ContDiff ℝ 1 F := by
    have hc : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ => q.1.2-l) :=
      contDiff_fst.snd.sub contDiff_const
    have ha : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ => (q.1.1,l+(q.1.2-l)*q.2)) :=
      contDiff_fst.fst.prodMk (contDiff_const.add (hc.mul contDiff_snd))
    exact hc.mul (hW.comp ha)
  let Q := intervalParamSlot F P
  have hI := intervalParam_deriv_jointC1 hF P 0 1
  have hpair : HasDerivAt (fun y : ℝ => (y,b y)) (1,v) x :=
    (hasDerivAt_id' x).prodMk hb
  have hG := hI.comp_hasDerivAt x hpair
  have hQ : Continuous Q := by
    have hc : Continuous (fderiv ℝ F) := continuous_iff_continuousAt.mpr (fun z => by
      have hz : ContDiffAt ℝ (0+1) F z := hF.contDiffAt
      exact hz.fderiv_right_succ.continuousAt)
    exact (hc.comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  let TD := fun z => fderiv ℝ W (x,l+c*z) (1,0)
  let UD := fun z => fderiv ℝ W (x,l+c*z) (0,1)
  let K := fun z => W (x,l+c*z) + c*z*UD z
  have hslot (z : ℝ) : Q z (1,v) =
      c * TD z + v * K z := by
    have hfixed : HasFDerivAt (fun p => F (p,z)) (Q z) P := by
      have hin : HasFDerivAt (fun p : ℝ × ℝ => (p,z))
          (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) P :=
        (hasFDerivAt_id P).prodMk (hasFDerivAt_const z P)
      exact (hF.differentiable (by decide) _).hasFDerivAt.comp P hin
    rw [← hfixed.fderiv]
    exact movingBoxIntegrand_deriv_apply P v (hW.differentiable (by decide) _)
  have hWcont : Continuous (fderiv ℝ W) := continuous_iff_continuousAt.mpr (fun z => by
    have hz : ContDiffAt ℝ (0+1) W z := hW.contDiffAt
    exact hz.fderiv_right_succ.continuousAt)
  have hA : Continuous (fun z : ℝ => (x,l+c*z)) :=
    continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))
  have hDv (w : ℝ × ℝ) :
      Continuous (fun z => fderiv ℝ W (x,l+c*z) w) :=
    (hWcont.comp hA).clm_apply continuous_const
  have hTD : Continuous TD := hDv (1,0)
  have hUD : Continuous UD := hDv (0,1)
  have hK : Continuous K :=
    (hW.continuous.comp hA).add ((continuous_const.mul continuous_id).mul hUD)
  have hFTC (z : ℝ) : HasDerivAt (fun z => z * W (x,l+c*z)) (K z) z := by
    have hP : HasDerivAt (fun t : ℝ => (x,l+c*t)) (0,c) z := by
      have hY : HasDerivAt (fun t : ℝ => l+c*t) c z := by
        simpa only [mul_one] using (((hasDerivAt_id' z).const_mul c).const_add l)
      exact (hasDerivAt_const z x).prodMk hY
    have h := (hW.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt z hP
    have hp : ((0:ℝ),c) = c • ((0:ℝ),1) := by simp
    rw [hp,map_smul,smul_eq_mul] at h
    have h' := (hasDerivAt_id' z).mul h
    change HasDerivAt (fun q : ℝ => q * W (x,l+c*q)) _ z at h'
    simpa [K,UD,Function.comp_def,mul_comm,mul_left_comm,mul_assoc,add_comm] using h'
  have hKint : (∫ z in (0:ℝ)..1, K z) = W (x,b x) := by
    have hKcalc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hFTC z)
      (hK.intervalIntegrable 0 1)
    have htop : l+c = b x := by dsimp only [c]; ring
    simpa only [one_mul,mul_one,mul_zero,add_zero,zero_mul,sub_zero,htop] using hKcalc
  have hTint : (∫ z in (0:ℝ)..1, c * TD z) =
      ∫ u in l..b x, fderiv ℝ W (x,u) (1,0) := by
    rw [intervalIntegral.integral_const_mul]
    have hh := intervalIntegral.smul_integral_comp_add_mul (a:=(0:ℝ)) (b:=1)
      (fun u => fderiv ℝ W (x,u) (1,0)) c l
    simpa only [smul_eq_mul,TD,mul_zero,add_zero,mul_one,c,show l+(b x-l) = b x by ring] using hh
  have hJet : (∫ z in (0:ℝ)..1, Q z) (1,v) =
      ((∫ u in l..b x, fderiv ℝ W (x,u) (1,0)) + v * W (x,b x)) := by
    rw [ContinuousLinearMap.intervalIntegral_apply (hQ.intervalIntegrable 0 1)]
    simp_rw [hslot]
    rw [intervalIntegral.integral_add ((hTD.const_mul c).intervalIntegrable 0 1)
      ((hK.const_mul v).intervalIntegrable 0 1),intervalIntegral.integral_const_mul v,hTint,hKint]
  have hg : HasDerivAt (fun y => ∫ z in (0:ℝ)..1, F ((y,b y),z))
    ((∫ z in (0:ℝ)..1, Q z) (1,v)) x := hG
  rw [hJet] at hg
  exact hg.congr_of_eventuallyEq (Eventually.of_forall (fun y => movingBoxPrimitive_unit W l (y,b y)))

end
end EMClassification

#print axioms EMClassification.movingBoxPrimitive_unit
#print axioms EMClassification.movingBoxPrimitive_graph_jet
