import DOC_ACTUAL_FLOWBOX_JOINT_DERIVATIVE

open Set
open scoped Manifold Topology ContDiff
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem stationary_written_joint_contDiffOn_top
    (φ : StationaryFlow M)
    (hφ : ContMDiff (RModel.prod STModel) STModel ∞ (fun a : ℝ × M => φ.eval a.1 a.2))
    (p q : M) (U : Set (ℝ × SpaceTimeModel))
    (he : ∀ a ∈ U, a.2 ∈ (extChartAt STModel p).target)
    (hd : ∀ a ∈ U, φ.eval a.1 ((extChartAt STModel p).symm a.2) ∈
      (chartAt SpaceTimeModel q).source) :
    ContDiffOn ℝ ∞ (fun a : ℝ × SpaceTimeModel =>
      extChartAt STModel q (φ.eval a.1 ((extChartAt STModel p).symm a.2))) U := by
  let e := extChartAt STModel p
  let d := extChartAt STModel q
  have hf : ContMDiffOn 𝓘(ℝ,ℝ × SpaceTimeModel) RModel ∞
      (Prod.fst : ℝ × SpaceTimeModel → ℝ) U :=
    contMDiffOn_iff_contDiffOn.mpr contDiff_fst.contDiffOn
  have hs : ContMDiffOn 𝓘(ℝ,ℝ × SpaceTimeModel) 𝓘(ℝ,SpaceTimeModel) ∞
      (Prod.snd : ℝ × SpaceTimeModel → SpaceTimeModel) U :=
    contMDiffOn_iff_contDiffOn.mpr contDiff_snd.contDiffOn
  have hei : ContMDiffOn 𝓘(ℝ,SpaceTimeModel) STModel ∞ e.symm e.target :=
    contMDiffOn_extChartAt_symm p
  have hcoord : ContMDiffOn 𝓘(ℝ,ℝ × SpaceTimeModel) (RModel.prod STModel) ∞
      (fun a : ℝ × SpaceTimeModel => (a.1,e.symm a.2)) U :=
    hf.prodMk (hei.comp hs he)
  have hgall : ContMDiffOn (RModel.prod STModel) STModel ∞
      (fun a : ℝ × M => φ.eval a.1 a.2) Set.univ := hφ.contMDiffOn
  have h11 : ContMDiffOn 𝓘(ℝ,ℝ × SpaceTimeModel) STModel ∞
      (fun a : ℝ × SpaceTimeModel => φ.eval a.1 (e.symm a.2)) U :=
    hgall.comp hcoord (by intro a _; exact Set.mem_univ _)
  have htgt : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) ∞ d (chartAt SpaceTimeModel q).source :=
    contMDiffOn_extChartAt
  exact contMDiffOn_iff_contDiffOn.mp (htgt.comp h11 hd)

theorem ClassificationInput.actualFlowboxMap_contDiffOn_top
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (i : Fin 4) :
    ∃ U : Set (ℝ × (actualFlowboxCoordinate i).ker),
      IsOpen U ∧ 0 ∈ U ∧ ContDiffOn ℝ ∞ (H.actualFlowboxMap x i) U := by
  let e := extChartAt STModel x.val
  let z : SpaceTimeModel := e x.val
  let Ψ : ℝ × SpaceTimeModel → M := fun a => H.flow.eval a.1 (e.symm a.2)
  let B : Set (ℝ × SpaceTimeModel) := univ ×ˢ e.target
  let W : Set (ℝ × SpaceTimeModel) := B ∩ Ψ ⁻¹' e.source
  have hx : x.val ∈ e.source := mem_extChartAt_source x.val
  have hz : z ∈ e.target := e.map_source hx
  have hB : IsOpen B := isOpen_univ.prod (isOpen_extChartAt_target x.val)
  have hΨ : ContinuousOn Ψ B := by
    have he : ContinuousOn (fun a : ℝ × SpaceTimeModel => e.symm a.2) B :=
      (continuousOn_extChartAt_symm x.val).comp continuous_snd.continuousOn (fun _ ha => ha.2)
    exact H.flow_smooth.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk he)
  have hW : IsOpen W := hΨ.isOpen_inter_preimage hB (isOpen_extChartAt_source x.val)
  have hw0 : ((0:ℝ),z) ∈ W := by
    refine ⟨⟨mem_univ _,hz⟩,?_⟩
    change H.flow.eval 0 (e.symm z) ∈ e.source
    rw [H.flow.zero, show e.symm z = x.val from e.left_inv hx]
    exact hx
  have hG : ContDiffOn ℝ ∞ (H.actualFlowboxWritten x) W := by
    refine stationary_written_joint_contDiffOn_top H.flow H.flow_smooth x.val x.val W
      (fun _ ha => ha.1.2) ?_
    intro a ha
    have hh : Ψ a ∈ e.source := ha.2
    simpa only [Ψ,e,extChartAt_source] using hh
  let L := (actualFlowboxCoordinate i).ker
  let J : (ℝ × L) →L[ℝ] (ℝ × SpaceTimeModel) :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap L.subtypeL
  let A : ℝ × L → ℝ × SpaceTimeModel := fun a => ((0:ℝ),z) + J a
  have hA : ContDiff ℝ ∞ A := contDiff_const.add J.contDiff
  have hA0 : A 0 = ((0:ℝ),z) := by
    change ((0:ℝ),z) + J 0 = ((0:ℝ),z)
    rw [map_zero,add_zero]
  refine ⟨A ⁻¹' W,hW.preimage hA.continuous,?_,?_⟩
  · change A 0 ∈ W
    rw [hA0]
    exact hw0
  · have hcomp : ContDiffOn ℝ ∞ (H.actualFlowboxWritten x ∘ A) (A ⁻¹' W) :=
      hG.comp hA.contDiffOn (fun _ ha => ha)
    have heq : H.actualFlowboxWritten x ∘ A = H.actualFlowboxMap x i := by
      funext a
      change H.actualFlowboxWritten x (0+a.1,z+(a.2 : SpaceTimeModel)) =
        H.actualFlowboxWritten x (a.1,z+(a.2 : SpaceTimeModel))
      rw [zero_add]
    exact heq ▸ hcomp
end EMClassification

#print axioms EMClassification.stationary_written_joint_contDiffOn_top
#print axioms EMClassification.ClassificationInput.actualFlowboxMap_contDiffOn_top
