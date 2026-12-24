import DOC_ACTUAL_FLOWBOX_SMOOTH_ZERO_SLICE_R2

open Set
open scoped Manifold ContDiff
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualFlowboxTransition_read
    (H : ClassificationInput (M:=M) (S:=S)) (x y : H.outside)
    (i j : Fin 4) (hj : actualFlowboxCoordinate j (H.actualFlowboxChartVelocity y) ≠ 0)
    (τ : ℝ) (O : Set (actualFlowboxCoordinate i).ker) (W : Set SpaceTimeModel)
    (hInv : ContDiffOn ℝ ∞ (H.actualFlowboxLocal y j hj).symm W)
    (hWT : W ⊆ (H.actualFlowboxLocal y j hj).target) :
    let e := extChartAt STModel x.val
    let d := extChartAt STModel y.val
    let C := fun v : (actualFlowboxCoordinate i).ker => e.symm (e x.val + (v : SpaceTimeModel))
    let g := fun v => d (H.flow.eval τ (C v))
    let u := fun v => (H.actualFlowboxLocal y j hj).symm (g v)
    (∀ v ∈ O, e x.val + (v : SpaceTimeModel) ∈ e.target) →
    (∀ v ∈ O, H.flow.eval τ (C v) ∈ d.source) →
    MapsTo g O W →
    (∀ v ∈ O, H.flow.eval (u v).1 (d.symm (d y.val + ((u v).2 : SpaceTimeModel))) ∈ d.source) →
    ContDiffOn ℝ ∞ (fun v => (u v).2) O ∧
    ∀ v ∈ O, H.flow.eval (τ - (u v).1) (C v) =
      d.symm (d y.val + ((u v).2 : SpaceTimeModel)) := by
  let e := extChartAt STModel x.val
  let d := extChartAt STModel y.val
  let L := (actualFlowboxCoordinate i).ker
  let A : L → SpaceTimeModel := fun v => e x.val + (v : SpaceTimeModel)
  let C : L → M := fun v => e.symm (A v)
  let f := H.actualFlowboxLocal y j hj
  let g : L → SpaceTimeModel := fun v => d (H.flow.eval τ (C v))
  let u := fun v : L => f.symm (g v)
  dsimp only
  intro he hd hg hu
  have hA : ContDiff ℝ ∞ A := contDiff_const.add L.subtypeL.contDiff
  have hC : ContMDiffOn 𝓘(ℝ,L) STModel ∞ C O :=
    (contMDiffOn_extChartAt_symm x.val).comp
      (contMDiffOn_iff_contDiffOn.mpr hA.contDiffOn) he
  have hτ : ContMDiffOn STModel STModel ∞ (H.flow.eval τ) (Set.univ : Set M) :=
    (H.metric_stationary τ).1.contMDiffOn
  have hΦ : ContMDiffOn 𝓘(ℝ,L) STModel ∞ (fun v : L => H.flow.eval τ (C v)) O :=
    hτ.comp hC (fun _ _ => mem_univ _)
  have hchart : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) ∞ d
      (chartAt SpaceTimeModel y.val).source := contMDiffOn_extChartAt
  have hG : ContDiffOn ℝ ∞ g O := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact hchart.comp hΦ (by
      intro v hv
      change H.flow.eval τ (C v) ∈ (chartAt SpaceTimeModel y.val).source
      have hdv : H.flow.eval τ (C v) ∈ d.source := hd v hv
      simpa only [d,extChartAt_source] using hdv)
  have hU : ContDiffOn ℝ ∞ u O := hInv.comp hG hg
  refine ⟨contDiff_snd.contDiffOn.comp hU (fun _ _ => mem_univ _),?_⟩
  intro v hv
  have hvT : g v ∈ f.target := hWT (hg hv)
  have hvEq : f (u v) = g v := f.right_inv hvT
  have hev : d (H.flow.eval (u v).1 (d.symm (d y.val + ((u v).2 : SpaceTimeModel)))) =
      d (H.flow.eval τ (C v)) := by
    change H.actualFlowboxMap y j (u v) = g v
    exact (H.actualFlowboxLocal_apply y j hj (u v)).symm.trans hvEq
  have hphys := d.injOn (hu v hv) (hd v hv) hev
  calc
    H.flow.eval (τ - (u v).1) (C v) =
        H.flow.eval (-(u v).1) (H.flow.eval τ (C v)) := by
      rw [← H.flow.add]
      have heq : τ - (u v).1 = -(u v).1 + τ :=
        (sub_eq_add_neg _ _).trans (add_comm _ _)
      rw [heq]
    _ = d.symm (d y.val + ((u v).2 : SpaceTimeModel)) := by
      rw [← hphys, ← H.flow.add, neg_add_cancel, H.flow.zero]
end EMClassification

#print axioms EMClassification.ClassificationInput.actualFlowboxTransition_read
