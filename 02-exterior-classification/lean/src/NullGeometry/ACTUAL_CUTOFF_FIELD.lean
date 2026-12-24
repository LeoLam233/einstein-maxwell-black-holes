import TOD6_ACTUAL_AFFINE_GRADIENT_SMOOTH

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

/-- The written test field is extended by zero off the actual chart
target. Its support lies in the affine image of the physical compact
cutoff support. Smoothness on the target is the genuine C¹ gradient. -/
theorem nullArea_actual_affine_cutoffField
    (g : MetricField M) (hg : SmoothTwoTensor g) (hLor : LorentzSignature g)
    {w φ : M → ℝ} (hw : ContMDiff STModel 𝓘(ℝ) ∞ w) (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ)
    (hK : HasCompactSupport w) (p : M) (z₀ : SpaceTimeModel)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hSrc : tsupport w ⊆ (extChartAt STModel p).source) :
    let e := extChartAt STModel p
    let F := L.toHomeomorph.trans (Homeomorph.addLeft z₀)
    let X := e.symm ∘ F
    let G := nullFluxBoxMetric (coordTensor g p) z₀ L
    let O := F ⁻¹' e.target
    let C := F.symm '' (e '' tsupport w)
    let V := O.indicator (fun y => w (X y) • chartGradient G (φ ∘ X) y)
    IsCompact C ∧ C ⊆ O ∧ support V ⊆ C ∧
    (∀ y ∈ O, ContDiffAt ℝ 1 V y) ∧
    (∀ y ∈ O, V =ᶠ[𝓝 y] (fun z => w (X z) • chartGradient G (φ ∘ X) z)) := by
  classical
  let e := extChartAt STModel p
  let F := L.toHomeomorph.trans (Homeomorph.addLeft z₀)
  let X := e.symm ∘ F
  let G := nullFluxBoxMetric (coordTensor g p) z₀ L
  let O := F ⁻¹' e.target
  let C := F.symm '' (e '' tsupport w)
  let U := fun y => w (X y) • chartGradient G (φ ∘ X) y
  let V := O.indicator U
  have hO : IsOpen O := (isOpen_extChartAt_target p).preimage F.continuous
  have hC : IsCompact C := (hK.image_of_continuousOn
    ((continuousOn_extChartAt p).mono hSrc)).image F.symm.continuous
  have hCO : C ⊆ O := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change F (F.symm (e x)) ∈ e.target
    rw [F.apply_symm_apply]
    exact e.map_source (hSrc hx)
  have hV : support V ⊆ C := by
    intro y hy
    by_cases hO' : y ∈ O
    · have hW : w (X y) ≠ 0 := by
        intro h
        apply hy
        change O.indicator U y = 0
        rw [indicator_of_mem hO']
        change w (X y) • _ = 0
        rw [h,zero_smul]
      have hts : X y ∈ tsupport w := subset_closure hW
      refine ⟨e (X y),⟨X y,hts,rfl⟩,?_⟩
      change F.symm (e (e.symm (F y))) = y
      rw [e.right_inv hO',F.symm_apply_apply]
    · exact False.elim (hy (indicator_of_notMem hO' _))
  have hGerm (y : SpaceTimeModel) (hy : y ∈ O) : V =ᶠ[𝓝 y] U :=
    (hO.eventually_mem hy).mono fun _ hz => indicator_of_mem hz _
  refine ⟨hC,hCO,hV,?_,hGerm⟩
  intro y hy
  have hF : ContDiffAt ℝ (1+1) (fun q : SpaceTimeModel => z₀+L q) y :=
    contDiffAt_const.add L.contDiff.contDiffAt
  have hs : ContDiffAt ℝ (1+1) (w ∘ e.symm) (F y) :=
    nullArea_actualTestWrite_smooth hw p hy
  have hW : ContDiffAt ℝ (1+1) (w ∘ X) y := hs.comp y hF
  have hGrad := nullArea_actual_affineGradient_contDiffAt g hg hLor hφ p z₀ y L hy
  have hU : ContDiffAt ℝ 1 U y := (hW.of_le (by decide)).smul hGrad
  exact hU.congr_of_eventuallyEq (hGerm y hy)

end
end EMClassification
#print axioms EMClassification.nullArea_actual_affine_cutoffField
