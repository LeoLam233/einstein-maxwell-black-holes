import TOD6_HORIZON_AFFINE_LIFT_GRADIENT_EQ_R2
import NULL_AREA_ACTUAL_TEST_WRITE_R2

open Set Filter Function
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

/-- A physical smooth scalar supported in a compact affine-chart
image has a globally smooth, support-preserving written test; its
true indicator gradient is the written chart gradient of this test. -/
theorem horizon_physical_test_write_smooth_read
    (p : M) (z : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (φ : M → ℝ) (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ)
    {K : Set SpaceTimeModel} (hK : IsCompact K) :
    let e := extChartAt STModel p
    let F := L.toHomeomorph.trans (Homeomorph.addLeft z)
    let X := e.symm ∘ F
    let O := F ⁻¹' e.target
    K ⊆ O → tsupport φ ⊆ X '' K →
    ∃ f : SpaceTimeModel → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ K ∧
      (∀ y ∈ O, φ (X y) = f y) ∧
      ∀ G : Cov2, O.indicator (chartGradient G (φ ∘ X)) = chartGradient G f := by
  dsimp only
  intro hMap hSupp
  let e := extChartAt STModel p
  let F := L.toHomeomorph.trans (Homeomorph.addLeft z)
  let X := e.symm ∘ F
  let O := F ⁻¹' e.target
  let f := O.indicator (φ ∘ X)
  have hO : IsOpen O := (isOpen_extChartAt_target p).preimage F.continuous
  have hInject : InjOn X O := by
    intro y hy y' hy' h
    exact F.injective (e.symm.injOn hy hy' h)
  have hSupport : tsupport f ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro y hy
    have hY : y ∈ O := by
      by_contra h
      exact hy (indicator_of_notMem h _)
    obtain ⟨a,ha,hax⟩ := hSupp (subset_tsupport φ (by
      intro h
      exact hy ((indicator_of_mem hY _).trans h)))
    exact (hInject (hMap ha) hY hax) ▸ ha
  have hR : ∀ y ∈ O, φ (X y) = f y := fun y hy => (indicator_of_mem hy (φ ∘ X)).symm
  refine ⟨f,?_,hSupport,hR,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ O
    · have hAt : ContMDiffAt STModel STModel ∞ e.symm (F y) :=
        (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hy)
      have hInner : ContDiffAt ℝ ∞ (φ ∘ e.symm) (F y) :=
        (hφ.contMDiffAt.comp (F y) hAt).contDiffAt
      have hC : ContDiffAt ℝ ∞ (φ ∘ X) y :=
        hInner.comp y (contDiffAt_const.add L.contDiff.contDiffAt)
      exact hC.congr_of_eventuallyEq ((hO.eventually_mem hy).mono fun a ha => hR a ha |>.symm)
    · have hZ : f =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hMap (hSupport h)))
      exact contDiffAt_const.congr_of_eventuallyEq hZ
  · intro G
    exact horizon_affine_lift_gradient_eq G p z L f φ (hSupport.trans hMap) hR

end
end EMClassification
#print axioms EMClassification.horizon_physical_test_write_smooth_read