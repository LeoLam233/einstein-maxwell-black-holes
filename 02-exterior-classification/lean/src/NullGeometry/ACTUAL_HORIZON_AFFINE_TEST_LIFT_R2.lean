import CAUSAL_ACTUAL_AUXILIARY_CHART_BUMP_R4
import TOD6_ACTUAL_ORIENTED_GRAPHBOX

open Set Filter Function
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

include H in
/-- A compactly supported smooth scalar in one physical affine chart
extends by zero to a genuine smooth test on the original spacetime.
No values of the coordinate inverse outside its true domain enter. -/
theorem actual_horizon_affine_test_lift
    (p : M) (z : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (f : SpaceTimeModel → ℝ) (hf : ContDiff ℝ ∞ f)
    {K : Set SpaceTimeModel} (hK : IsCompact K) (hfK : tsupport f ⊆ K)
    (hMap : ∀ y ∈ K, z+L y ∈ (extChartAt STModel p).target) :
    let e := extChartAt STModel p
    let X := fun y => e.symm (z+L y)
    ∃ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ X '' K ∧
      ∀ y, z+L y ∈ e.target → φ (X y) = f y := by
  let _ : T2Space M := H.hausdorff
  let e := extChartAt STModel p
  let F := L.toHomeomorph.trans (Homeomorph.addLeft z)
  let X := fun y => e.symm (z+L y)
  let q := fun x => L.symm (e x-z)
  let φ := e.source.indicator (f ∘ q)
  let C := X '' K
  have hCont : ContinuousOn X K :=
    (continuousOn_extChartAt_symm p).comp F.continuous.continuousOn hMap
  have hC : IsCompact C := hK.image_of_continuousOn hCont
  have hCs : C ⊆ e.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact e.map_target (hMap y hy)
  have hInv (x : M) (hx : x ∈ e.source) : X (q x) = x := by
    change e.symm (z+L (L.symm (e x-z))) = x
    rw [L.apply_symm_apply,show z+(e x-z)=e x by abel,e.left_inv hx]
  have hZero (x : M) (hx : x ∉ C) : φ x = 0 := by
    classical
    by_cases hxs : x ∈ e.source
    · have hOut : q x ∉ tsupport f := fun hh => hx ⟨q x,hfK hh,hInv x hxs⟩
      have hF : f (q x) = 0 := by
        by_contra hh
        exact hOut (subset_tsupport _ hh)
      simpa only [φ,indicator_of_mem hxs,comp_apply] using hF
    · exact indicator_of_notMem hxs _
  have hSupport : tsupport φ ⊆ C :=
    closure_minimal (fun x hx => by by_contra h; exact hx (hZero x h)) hC.isClosed
  refine ⟨φ,?_,hC.of_isClosed_subset isClosed_closure hSupport,hSupport,?_⟩
  · intro x
    by_cases hx : x ∈ e.source
    · have hN : (chartAt SpaceTimeModel p).source ∈ 𝓝 x := by
        simpa only [e,extChartAt_source] using (isOpen_extChartAt_source p).mem_nhds hx
      have heOn : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) ∞ e
          (chartAt SpaceTimeModel p).source := contMDiffOn_extChartAt
      have he : ContMDiffAt STModel 𝓘(ℝ,SpaceTimeModel) ∞ e x := heOn.contMDiffAt hN
      have hψ : ContDiff ℝ ∞ (fun y : SpaceTimeModel => f (L.symm (y-z))) :=
        hf.comp (L.symm.contDiff.comp (contDiff_id.sub contDiff_const))
      have hloc : ContMDiffAt STModel 𝓘(ℝ) ∞ (f ∘ q) x :=
        (contMDiff_iff_contDiff.mpr hψ).contMDiffAt.comp x he
      apply hloc.congr_of_eventuallyEq
      filter_upwards [(isOpen_extChartAt_source p).mem_nhds hx] with y hy
      exact indicator_of_mem hy _
    · have hxC : x ∉ C := fun h => hx (hCs h)
      have hc : ContMDiffAt STModel 𝓘(ℝ) ∞ (fun _ : M => (0:ℝ)) x := contMDiffAt_const
      apply hc.congr_of_eventuallyEq
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hxC] with y hy
      exact hZero y hy
  · intro y hy
    have hX : X y ∈ e.source := e.map_target hy
    rw [show φ (X y) = f (q (X y)) from indicator_of_mem hX _]
    change f (L.symm (e (e.symm (z+L y))-z)) = _
    rw [e.right_inv hy,show z+L y-z = L y by abel,L.symm_apply_apply]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_affine_test_lift