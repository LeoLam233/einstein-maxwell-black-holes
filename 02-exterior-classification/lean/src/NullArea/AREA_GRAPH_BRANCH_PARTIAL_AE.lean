import NULL_AREA_BASE_SPLIT_HORIZONTAL_R5

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- On a measurable actual graph coincidence set, the selected
global Lipschitz height and the smooth regular branch differ in no
horizontal derivative almost everywhere. The proof uses ordinary
one-dimensional derivatives along the true measure-preserving
coordinate fibres. -/
theorem nullArea_graph_branch_partial_ae {A : Set SpaceModel} (hA : MeasurableSet A)
    {b q : SpaceModel → ℝ} (he : EqOn b q A)
    (hb : ∀ᵐ x : SpaceModel, DifferentiableAt ℝ b x)
    (hq : ∀ x ∈ A, DifferentiableAt ℝ q x) (i : Fin 3) :
    (fun x => fderiv ℝ b x (nullAreaWrittenAxis i)) =ᵐ[volume.restrict A]
      (fun x => fderiv ℝ q x (nullAreaWrittenAxis i)) := by
  let e := nullAreaBaseSplit i
  let μ : Measure LabelPlane := volume
  let S : Set (LabelPlane × ℝ) := e.symm ⁻¹' A
  have hS : MeasurableSet S := hA.preimage e.symm.measurable
  have hmap : MeasurePreserving e volume (μ.prod volume) := nullAreaBaseSplit_preserving i
  let db := fun p : LabelPlane × ℝ => fderiv ℝ b (e.symm p) (nullAreaWrittenAxis i)
  let dq := fun p : LabelPlane × ℝ => fderiv ℝ q (e.symm p) (nullAreaWrittenAxis i)
  let B := fun y : LabelPlane => fun r : ℝ => b (e.symm (y,r))
  let Q := fun y : LabelPlane => fun r : ℝ => q (e.symm (y,r))
  have hdb : Measurable db :=
    (measurable_fderiv_apply_const ℝ b (nullAreaWrittenAxis i)).comp e.symm.measurable
  have hdq : Measurable dq :=
    (measurable_fderiv_apply_const ℝ q (nullAreaWrittenAxis i)).comp e.symm.measurable
  have hBp : ∀ᵐ p ∂μ.prod volume, DifferentiableAt ℝ b (e.symm p) := by
    rw [← hmap.map_eq,e.measurableEmbedding.ae_map_iff]
    simpa only [MeasurableEquiv.symm_apply_apply] using hb
  have hf : ∀ᵐ y ∂μ, ∀ᵐ r ∂volume.restrict ((Prod.mk y) ⁻¹' S), HasDerivAt (B y) (db (y,r)) r := by
    filter_upwards [Measure.ae_ae_of_ae_prod hBp] with y hy
    exact ae_restrict_of_ae (hy.mono fun r hr => nullAreaBaseSplit_height_hasDerivAt i y r hr)
  have hg : ∀ᵐ y ∂μ, ∀ᵐ r ∂volume.restrict ((Prod.mk y) ⁻¹' S), HasDerivAt (Q y) (dq (y,r)) r := by
    apply Filter.Eventually.of_forall
    intro y
    have hY : MeasurableSet ((Prod.mk y) ⁻¹' S) :=
      hS.preimage (measurable_const.prodMk measurable_id)
    filter_upwards [ae_restrict_mem hY] with r hr
    exact nullAreaBaseSplit_height_hasDerivAt i y r (hq _ hr)
  have hEq : db =ᵐ[(μ.prod volume).restrict S] dq := graph_fiber_deriv_ae_eq μ hS hdb hdq
    (fun p hp => he hp) hf hg
  have hEq' := (ae_restrict_iff' hS).1 hEq
  rw [← hmap.map_eq,e.measurableEmbedding.ae_map_iff] at hEq'
  apply (ae_restrict_iff' hA).2
  simpa only [S,db,dq,MeasurableEquiv.symm_apply_apply,mem_preimage] using hEq'

end
end EMClassification
#print axioms EMClassification.nullArea_graph_branch_partial_ae
