import TOD6_OTHER_END_ACTUAL_INTRINSIC_MARKED_UNIT_ARC_STAYS_IN_BOTH_FIXED_ORIGINAL_SHEETS
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- The true local arc condition depends only on the germs of the
native position and the actual side-label path. -/
theorem OtherEndOriginalSmallMarkedArcAt.congr_germ
    {Q : OriginalKIDEndContext (M:=M) (S:=S)} {x₀ : Q.raw.outside} {s R t : ℝ}
    {c c' : ℝ → SpaceModel} {l l' : ℝ → OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)}
    (H : OtherEndOriginalSmallMarkedArcAt Q x₀ s R c l t)
    (hc : c'=ᶠ[𝓝 t] c) (hl : l'=ᶠ[𝓝 t] l) :
    OtherEndOriginalSmallMarkedArcAt Q x₀ s R c' l' t := by
  obtain ⟨hC,hL,hTrue⟩ := H
  refine ⟨hC.congr_of_eventuallyEq hc,hL.congr_of_eventuallyEq hl,?_⟩
  filter_upwards [hTrue,hc,hl,eventually_eventually_nhds.mpr hc] with z hz hc' hl' hN
  have hE : c' =ᶠ[𝓝 z] c := hN
  simpa only [hc',hl',hE.deriv_eq] using hz

/-- Both signed translations of the parameter preserve the same
physical unit speed, original marker and small-angle property. -/
theorem OtherEndOriginalSmallMarkedArcAt.signed_clock_shift
    {Q : OriginalKIDEndContext (M:=M) (S:=S)} {x₀ : Q.raw.outside} {s R : ℝ}
    (c : ℝ → SpaceModel) (l : ℝ → OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside))
    (a b σ t : ℝ) (hσ : σ=1 ∨ σ= -1)
    (H : OtherEndOriginalSmallMarkedArcAt Q x₀ s R c l (a+σ*(t-b))) :
    let F := fun z => a+σ*(z-b)
    OtherEndOriginalSmallMarkedArcAt Q x₀ s R (c ∘ F) (l ∘ F) t := by
  intro F
  obtain ⟨hc,hl,hT⟩ := H
  change ContDiffAt ℝ 2 c (F t) at hc
  change ContinuousAt l (F t) at hl
  have hF : ContDiff ℝ 2 F := by dsimp [F]; fun_prop
  have hD (z : ℝ) : HasDerivAt F σ z := by
    have h := ((((hasDerivAt_id z).sub_const b).const_mul σ).const_add a)
    simpa [F] using h
  have hc₁ : ContDiffAt ℝ 1 c (F t) := hc.of_le (by norm_num)
  have hNear : ∀ᶠ z in 𝓝 t, ContDiffAt ℝ 1 c (F z) :=
    hF.continuous.continuousAt.tendsto.eventually (hc₁.eventually (by decide))
  refine ⟨hc.comp t hF.contDiffAt,hl.comp hF.continuous.continuousAt,?_⟩
  filter_upwards [hF.continuous.continuousAt.tendsto.eventually hT,hNear] with z hz hZ
  obtain ⟨hRad,hu,B,hx,hL,hs⟩ := hz
  refine ⟨hRad,?_,B,hx,hL,hs⟩
  have hv : deriv (c ∘ F) z = σ • deriv c (F z) := (hZ.differentiableAt_one.hasDerivAt.scomp z (hD z)).deriv
  rw [hv]
  change Q.raw.otherEndActualCutBilinear Q.selectedEnd (c (F z)) (σ • deriv c (F z)) (σ • deriv c (F z))=1
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,hu,mul_one]
  rcases hσ with h|h <;> rw [h] <;> norm_num

end
end EMClassification
#print axioms EMClassification.OtherEndOriginalSmallMarkedArcAt.congr_germ
#print axioms EMClassification.OtherEndOriginalSmallMarkedArcAt.signed_clock_shift
