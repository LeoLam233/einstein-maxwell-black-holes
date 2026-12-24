import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_AUTONOMOUS_FIELD_R3
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

abbrev OriginalMarkedFrameState:=GeodesicState×(SpaceTimeModel×SpaceTimeModel)

def originalMarkedFrameSlot (G:Cov2) (lam:SpaceTimeModel→SpaceTimeModel→L[ℝ]ℝ)
    (x v e:SpaceTimeModel) : SpaceTimeModel :=
  -(horizonGeneratorCovectorDerivative G lam x v e) • v-chartGamma G x v e

/-- The velocity is a genuine phase slot, not an auxiliary smooth extension
to ambient spacetime. All three slots use exactly the same physical law. -/
def originalMarkedFrameField (G:Cov2) (lam:SpaceTimeModel→SpaceTimeModel→L[ℝ]ℝ)
    (q:OriginalMarkedFrameState) : OriginalMarkedFrameState :=
  let x:=q.1.1
  let v:=q.1.2
  ((v,originalMarkedFrameSlot G lam x v v),
    (originalMarkedFrameSlot G lam x v q.2.1,originalMarkedFrameSlot G lam x v q.2.2))

theorem other_end_actual_native_carried_velocity_and_screen_frame_field_is_smooth_on_its_original_phase_space
    (G:Cov2) (lam:SpaceTimeModel→SpaceTimeModel→L[ℝ]ℝ) (q:OriginalMarkedFrameState)
    (hlam:ContDiffAt ℝ ∞ lam q.1.1) (hΓ:ContDiffAt ℝ ∞ (chartGamma G) q.1.1) :
    ContDiffAt ℝ ∞ (originalMarkedFrameField G lam) q := by
  let x:=fun u:OriginalMarkedFrameState => u.1.1
  let v:=fun u:OriginalMarkedFrameState => u.1.2
  have hx : ContDiffAt ℝ ∞ x q := contDiffAt_fst.fst
  have hv : ContDiffAt ℝ ∞ v q := contDiffAt_fst.snd
  have hd:=((hlam.fderiv_right (by simp)).comp q hx).clm_apply hv
  have hC:=(hΓ.comp q hx).clm_apply hv
  have hΛ:=hlam.comp q hx
  have hslot (e:OriginalMarkedFrameState→SpaceTimeModel) (he:ContDiffAt ℝ ∞ e q) :
      ContDiffAt ℝ ∞ (fun u => originalMarkedFrameSlot G lam (x u) (v u) (e u)) q := by
    have hc:=hC.clm_apply he
    exact (((hd.clm_apply he).sub (hΛ.clm_apply hc)).neg.smul hv).sub hc
  exact (hv.prodMk (hslot v hv)).prodMk ((hslot _ contDiffAt_snd.fst).prodMk (hslot _ contDiffAt_snd.snd))

/-- Differentiating the *same* normalization in this chart pays kappa.
In particular its physical value is the covector jet on the diagonal,
so that it is a smooth function of native marked data. -/
theorem other_end_actual_true_radical_normalized_velocity_is_a_third_slot_of_the_native_carried_frame_equation
    (G:Cov2) (lam:SpaceTimeModel→SpaceTimeModel→L[ℝ]ℝ) (x v:ℝ→SpaceTimeModel)
    (s κ:ℝ) (d:SpaceTimeModel) (hx:HasDerivAt x (v s) s) (hv:HasDerivAt v d s)
    (hLam:DifferentiableAt ℝ lam (x s)) (hOne:∀ᶠ t:ℝ in 𝓝 s,lam (x t) (v t)=1)
    (hRad:d+chartGamma G (x s) (v s) (v s)=κ • v s) :
    κ= -(horizonGeneratorCovectorDerivative G lam (x s) (v s) (v s)) ∧
      HasDerivAt v (originalMarkedFrameSlot G lam (x s) (v s) (v s)) s := by
  have hD:=(hLam.hasFDerivAt.comp_hasDerivAt s hx).clm_apply hv
  change HasDerivAt (fun t => lam (x t) (v t)) (fderiv ℝ lam (x s) (v s) (v s)+lam (x s) d) s at hD
  have hz : HasDerivAt (fun t => lam (x t) (v t)) 0 s := (hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq hOne
  have hVal:=hD.unique hz
  have hR:=congrArg (lam (x s)) hRad
  simp only [map_add,map_smul,smul_eq_mul,hOne.self_of_nhds,mul_one] at hR
  have hk : κ= -(horizonGeneratorCovectorDerivative G lam (x s) (v s) (v s)) := by
    unfold horizonGeneratorCovectorDerivative
    linarith only [hVal,hR]
  refine ⟨hk,?_⟩
  apply hv.congr_deriv
  change d= -(horizonGeneratorCovectorDerivative G lam (x s) (v s) (v s)) • v s-chartGamma G (x s) (v s) (v s)
  rw [←hk,←hRad,add_sub_cancel_right]

end
end EMClassification
#print axioms EMClassification.other_end_actual_native_carried_velocity_and_screen_frame_field_is_smooth_on_its_original_phase_space
#print axioms EMClassification.other_end_actual_true_radical_normalized_velocity_is_a_third_slot_of_the_native_carried_frame_equation
