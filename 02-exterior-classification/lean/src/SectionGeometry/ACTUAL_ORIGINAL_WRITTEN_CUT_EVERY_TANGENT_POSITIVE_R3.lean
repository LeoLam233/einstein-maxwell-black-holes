import DOC_ACTUAL_LOCAL_CUT_WRITTEN_GEOMETRY_R3
import TOD6_HORIZON_ACTUAL_CUT_SPACELIKE_CHART_VARIATION_R5

open Set Filter Function
open scoped Manifold ContDiff Topology
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The actual old embedded cut has a spacelike written tangent
on the whole genuine chart overlap, not just its centre. -/
theorem ClassificationInput.actualS1_original_old_cut_native_tangent_is_spacelike_on_whole_chart
    (H : ClassificationInput (M:=M) (S:=S)) (p : S) (z : SpaceModel) :
    let e := extChartAt CutModel p
    let d := extChartAt STModel (H.cut.inclusion p)
    let q := H.cut.inclusion∘e.symm
    z∈e.target→q z∈d.source→∀ w : SpaceModel,w≠0→
      0<chartB (coordTensor H.g (H.cut.inclusion p)) (d (q z))
        (fderiv ℝ (d∘q) z w) (fderiv ℝ (d∘q) z w) := by
  intro e d q Z Q w w0
  let y := e.symm z
  let E : SpaceModel→L[ℝ]SpaceModel := mfderiv 𝓘(ℝ,SpaceModel) CutModel e.symm z
  let C : SpaceModel→L[ℝ]SpaceModel := mfderiv CutModel 𝓘(ℝ,SpaceModel) e y
  have CE := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I:=CutModel) (x:=p) Z
  have R : range CutModel=(univ : Set SpaceModel) := by simp [CutModel]
  rw [R,mfderivWithin_univ] at CE
  have Es : Surjective E := by
    intro a
    exact ⟨C a,congrArg (fun f : SpaceModel→L[ℝ]SpaceModel=>f a) CE⟩
  have Ei : Injective E :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=E.toLinearMap) rfl).mpr Es
  have u0 : E w≠0 := fun D=>w0 (Ei (D.trans E.map_zero.symm))
  have Hsm : ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ e.symm e.target :=
    contMDiffOn_extChartAt_symm p
  have me : MDifferentiableAt 𝓘(ℝ,SpaceModel) CutModel e.symm z :=
    (Hsm.contMDiffAt ((isOpen_extChartAt_target p).mem_nhds Z)).mdifferentiableAt (by simp)
  have mi : MDifferentiableAt CutModel STModel H.cut.inclusion y :=
    H.cut.smooth.contMDiffAt.mdifferentiableAt (by simp)
  have K : mfderiv 𝓘(ℝ,SpaceModel) STModel q z w=
      mfderiv CutModel STModel H.cut.inclusion y (E w) :=
    congrArg (fun f : SpaceModel→L[ℝ]SpaceTimeModel=>f w) (mfderiv_comp z mi me)
  have K' := (H.actualLocalCut_written_deriv p z w Z Q).trans K
  have F := chartB_read_at_source H.g (H.cut.inclusion p) (q z) Q
    (fderiv ℝ (d∘q) z w) (fderiv ℝ (d∘q) z w)
  rw [F]
  change 0<H.g (q z)
    (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel d.symm (d (q z)) (fderiv ℝ (d∘q) z w))
    (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel d.symm (d (q z)) (fderiv ℝ (d∘q) z w))
  change mfderiv 𝓘(ℝ,SpaceTimeModel) STModel d.symm (d (q z)) (fderiv ℝ (d∘q) z w)=
    mfderiv CutModel STModel H.cut.inclusion y (E w) at K'
  rw [K']
  exact H.cut.spacelike y (E w) u0

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_old_cut_native_tangent_is_spacelike_on_whole_chart
