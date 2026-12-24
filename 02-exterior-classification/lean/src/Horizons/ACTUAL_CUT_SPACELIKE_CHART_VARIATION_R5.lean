import TOD6_HORIZON_GENERATOR_ACTUAL_ORIGINAL_CUT_TRANSVERSE_TANGENT_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M]  [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The endpoint variation is supplied by the original embedded
spacelike cut itself, in its own actual coordinates. -/
theorem ClassificationInput.original_cut_actual_chart_spacelike_variation
    (H : ClassificationInput (M:=M) (S:=S)) (x : S) :
    let p := H.cut.inclusion x
    ∃ (f : SpaceModel → SpaceTimeModel) (J : SpaceModel →L[ℝ] SpaceTimeModel),
      f 0 = extChartAt STModel p p ∧ HasFDerivAt f J 0 ∧
      (∀ᶠ q in 𝓝 (0:SpaceModel), (extChartAt STModel p).symm (f q) ∈ range H.cut.inclusion) ∧
      (∀ v : SpaceModel, v ≠ 0 → 0 < chartB (coordTensor H.g p) (f 0) (J v) (J v)) := by
  dsimp only
  let p := H.cut.inclusion x
  let e := extChartAt CutModel x
  let d := extChartAt STModel p
  let F := writtenInExtChartAt CutModel STModel x H.cut.inclusion
  let f := fun y : SpaceModel => F (e x + y)
  let J : SpaceModel →L[ℝ] SpaceTimeModel := mfderiv CutModel STModel H.cut.inclusion x
  have hx : x ∈ e.source := mem_extChartAt_source x
  have hp : p ∈ d.source := mem_extChartAt_source p
  have hf0 : f 0 = d p := by
    change d (H.cut.inclusion (e.symm (e x+0))) = d p
    rw [add_zero,e.left_inv hx]
  have hDiff : MDifferentiableAt CutModel STModel H.cut.inclusion x :=
    H.cut.smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hWithin : HasFDerivWithinAt F J (range CutModel) (e x) :=
    hDiff.hasMFDerivAt.2
  have hRange : range CutModel = (univ : Set SpaceModel) := by simp [CutModel]
  have hdU : HasFDerivWithinAt F J (univ : Set SpaceModel) (e x) := hRange ▸ hWithin
  have hD : HasFDerivAt F J (e x) := hasFDerivWithinAt_univ.mp hdU
  have ha : HasFDerivAt (fun y : SpaceModel => e x + y)
      (ContinuousLinearMap.id ℝ SpaceModel) 0 := by simpa using (hasFDerivAt_id (0:SpaceModel)).const_add (e x)
  have hf : HasFDerivAt f J 0 := by
    have he : HasFDerivAt F J ((fun y : SpaceModel => e x + y) 0) := by simpa only [add_zero] using hD
    simpa only [f,Function.comp_def,ContinuousLinearMap.comp_id] using he.comp 0 ha
  have hC : ContinuousAt (fun y : SpaceModel => H.cut.inclusion (e.symm (e x+y))) 0 := by
    have hO : IsOpen e.target := isOpen_extChartAt_target x
    have hInv := (continuousOn_extChartAt_symm x).continuousAt (hO.mem_nhds (e.map_source hx))
    exact H.cut.smooth.continuous.continuousAt.comp (hInv.comp_of_eq ha.continuousAt (by simp))
  have hCut : ∀ᶠ y in 𝓝 (0:SpaceModel), d.symm (f y) ∈ range H.cut.inclusion := by
    have hs : H.cut.inclusion (e.symm (e x+0)) ∈ d.source := by simpa only [add_zero,e.left_inv hx] using hp
    filter_upwards [hC.eventually ((isOpen_extChartAt_source p).mem_nhds hs)] with y hy
    exact ⟨e.symm (e x + y),(d.left_inv hy).symm⟩
  have hInv (w : TVec p) : chartBackward p p w = w := by
    have h := chartBackward_forward p p hp w
    change chartBackward p p (mfderiv STModel STModel d p w) = w at h
    rw [mfderiv_extChartAt_self (I:=STModel) (x:=p)] at h
    exact h
  refine ⟨f,J,hf0,hf,hCut,?_⟩
  intro v hv
  rw [hf0,chartB_read_at_source H.g p p hp]
  exact lt_of_lt_of_eq (H.cut.spacelike x v hv)
    (congrArg₂ (fun u w : TVec p => H.g p u w) (hInv (J v)).symm (hInv (J v)).symm)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_cut_actual_chart_spacelike_variation
