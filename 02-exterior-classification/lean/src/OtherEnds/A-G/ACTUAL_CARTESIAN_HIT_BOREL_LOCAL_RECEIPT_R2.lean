import TOD6_OTHER_END_ACTUAL_C2_OPEN_WINDOWS
import TOD6_OTHER_END_ACTUAL_LOCAL_TIME_BOREL_EXTENSION_R2
import TOD6_OTHER_END_ACTUAL_LOCAL_CUT_TIME_ADMITTED_ON_SPHERE_R2
open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput.ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {R : ℝ} {hR : H.R < R} {E : H.ActualSphereRay x₀ hR}
  {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}
attribute [local instance] actualPathCoverTopology

/-- Convert a real Cartesian hit germ directly into a measurable time
on the true initial sphere labels, then test admitting the SAME flight
on a whole open sphere neighborhood. -/
theorem Shot.other_end_actual_cartesian_hit_produces_Borel_local_receipt
    (h : E.Shot E.start s k f) (hs : H.GoodSphere R)
    (A : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (T : Set M) (hSub : T ⊆ range H.cut.inclusion)
    (τ : LabelPlane → ℝ) (X : LabelPlane → SpaceModel) :
    let a := E.final
    let j := extChartAt LabelPlaneModel a
    let z := j a
    τ z = s → ContDiffAt ℝ (1+1) τ z → ContinuousAt X z → A.R₀ < ‖X z‖ →
    (∀ᶠ b in 𝓝 z, H.sphereRayEndpoint R E.time (τ b,j.symm b) = A.ι (X b)) →
    ∃ U : Set ActualEndUnitSphere, IsOpen U ∧ a ∈ U ∧
      ∃ σ : ActualEndUnitSphere → ℝ, Measurable σ ∧
        ∀ b ∈ U, b ∈ H.otherEndActualHitSphereLabels x₀ hR E.time T ↔
          H.admittedRay x₀ hR E.time b (σ b) ∧ H.sphereRayEndpoint R E.time (σ b,b) ∈ T := by
  intro a j z hτ hτC hX hRad hWrite
  have haSrc : a ∈ j.source := mem_extChartAt_source a
  have hjo : IsOpen j.source := isOpen_extChartAt_source a
  have hjc : ContinuousAt j a :=
    (continuousOn_extChartAt a).continuousAt (hjo.mem_nhds haSrc)
  obtain ⟨V,hVo,hVz,hVC⟩ := other_end_actual_C2_germ_has_open_C2_window τ z hτC
  obtain ⟨σ,hσ,hRead⟩ := other_end_locally_written_hit_time_has_measurable_extension a V hVo τ
    hVC.continuousOn
  have hSrc : ∀ᶠ b in 𝓝 a, b ∈ j.source := hjo.eventually_mem haSrc
  have hEq : σ =ᶠ[𝓝 a] τ ∘ j := by
    filter_upwards [hSrc,hjc.eventually_mem (hVo.mem_nhds hVz)] with b hb hv
    exact hRead b hb hv
  have hσa : σ a = s := hEq.self_of_nhds.trans hτ
  have hσc : ContinuousAt σ a := ((hτC.continuousAt : ContinuousAt τ (j a)).comp (f:=fun b => j b) hjc).congr hEq.symm
  have hRad' : ∀ᶠ b in 𝓝 z, A.R₀ < ‖X b‖ :=
    hX.norm.eventually_mem (Ioi_mem_nhds hRad)
  have hCut : ∀ᶠ b in 𝓝 a, H.sphereRayEndpoint R E.time (σ b,b) ∈ range H.cut.inclusion := by
    filter_upwards [hEq,hSrc,hjc.tendsto.eventually hWrite,hjc.tendsto.eventually hRad'] with b hb hbs hbw hbr
    have hθ : σ b = τ (j b) := hb
    rw [j.left_inv hbs] at hbw
    rw [hθ,hbw]
    exact ⟨A.cutChart (X (j b)),(A.sameCut hbr).symm⟩
  obtain ⟨U,hU,hUo,haU⟩ := mem_nhds_iff.mp
    (h.other_end_local_cut_time_reads_actual_admitted_labels hs σ hσa hσc hCut T hSub)
  exact ⟨U,hUo,haU,σ,hσ,hU⟩

end ClassificationInput.ActualSphereRay
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.other_end_actual_cartesian_hit_produces_Borel_local_receipt

