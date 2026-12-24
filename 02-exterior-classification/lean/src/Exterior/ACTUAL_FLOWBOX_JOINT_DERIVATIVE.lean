import DOC_ACTUAL_FLOWBOX_CHART_PIVOT_R2
import STATIONARY_WRITTEN_CHART_CORE_R3
import CHRONOLOGY_PHYSICAL_CHART_BRIDGE_R4

open Set Filter
open scoped Manifold Topology

namespace EMClassification

theorem actualFlowboxWritten_fderiv (G : ℝ × SpaceTimeModel → SpaceTimeModel)
    (z w : SpaceTimeModel) (hg : DifferentiableAt ℝ G ((0:ℝ),z))
    (ht : HasDerivAt (fun t : ℝ => G (t,z)) w 0)
    (hs : ∀ᶠ y in nhds z, G (0,y) = y) (a : ℝ) (v : SpaceTimeModel) :
    fderiv ℝ G ((0:ℝ),z) (a,v) = a • w + v := by
  have heq : (fun y : SpaceTimeModel => G (0,y)) =ᶠ[𝓝 z] id := hs
  have hsp : fderiv ℝ (fun y : SpaceTimeModel => G (0,y)) z =
      ContinuousLinearMap.id ℝ SpaceTimeModel :=
    heq.fderiv_eq.trans fderiv_id
  have hti : fderiv ℝ (fun t : ℝ => G (t,z)) 0 a = a • w :=
    congrArg (fun L : ℝ →L[ℝ] SpaceTimeModel => L a) ht.hasFDerivAt.fderiv
  have hadd : ((a,0) + (0,v) : ℝ × SpaceTimeModel) = (a,v) :=
    Prod.ext (add_zero a) (zero_add v)
  calc
    fderiv ℝ G (0,z) (a,v) = fderiv ℝ G (0,z) ((a,0)+(0,v)) := congrArg _ hadd.symm
    _ = fderiv ℝ G (0,z) (a,0) + fderiv ℝ G (0,z) (0,v) := map_add _ _ _
    _ = a • w + v := by
      rw [← jointChartTimeDifferential_eq_slice G 0 a z hg,
        ← jointChartSpatialDifferential_eq_slice G 0 z v hg, hti, hsp, ContinuousLinearMap.id_apply]

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

noncomputable def ClassificationInput.actualFlowboxWritten
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside)
    (a : ℝ × SpaceTimeModel) : SpaceTimeModel :=
  let e := extChartAt STModel x.val
  e (H.flow.eval a.1 (e.symm a.2))

theorem ClassificationInput.actualFlowboxWritten_hasFDerivAt
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) :
    let e := extChartAt STModel x.val
    let z : SpaceTimeModel := e x.val
    let G := H.actualFlowboxWritten x
    ContDiffAt ℝ 1 G ((0:ℝ),z) ∧
      HasFDerivAt G (fderiv ℝ G ((0:ℝ),z)) ((0:ℝ),z) ∧
      ∀ (a : ℝ) (v : SpaceTimeModel), fderiv ℝ G ((0:ℝ),z) (a,v) =
        a • H.actualFlowboxChartVelocity x + v := by
  let p := x.val
  let e := extChartAt STModel p
  let z : SpaceTimeModel := e p
  let Ψ : ℝ × SpaceTimeModel → M := fun a => H.flow.eval a.1 (e.symm a.2)
  let B : Set (ℝ × SpaceTimeModel) := univ ×ˢ e.target
  let U : Set (ℝ × SpaceTimeModel) := B ∩ Ψ ⁻¹' e.source
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hz : z ∈ e.target := e.map_source hp
  have hB : IsOpen B := isOpen_univ.prod (isOpen_extChartAt_target p)
  have hΨ : ContinuousOn Ψ B := by
    have he : ContinuousOn (fun a : ℝ × SpaceTimeModel => e.symm a.2) B :=
      (continuousOn_extChartAt_symm p).comp continuous_snd.continuousOn (fun _ ha => ha.2)
    exact H.flow_smooth.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk he)
  have hU : IsOpen U := hΨ.isOpen_inter_preimage hB (isOpen_extChartAt_source p)
  have h0 : ((0:ℝ),z) ∈ U := by
    refine ⟨⟨mem_univ _,hz⟩,?_⟩
    change H.flow.eval 0 (e.symm z) ∈ e.source
    rw [H.flow.zero, show e.symm z = p from e.left_inv hp]
    exact hp
  have hsm : ContDiffOn ℝ 1 (H.actualFlowboxWritten x) U := by
    refine stationary_written_joint_contDiffOn H.flow (H.flow_smooth.of_le (by simp)) p p U
      (fun _ ha => ha.1.2) ?_
    intro a ha
    have hmem : Ψ a ∈ e.source := ha.2
    simpa only [Ψ,e,extChartAt_source] using hmem
  have hdiff := (hsm.differentiableOn (by simp) ((0:ℝ),z) h0).differentiableAt (hU.mem_nhds h0)
  obtain ⟨hc,hgen⟩ := H.complete_generator p
  let c : ℝ → M := fun t => H.flow.eval t p
  have hc0 : c 0 = p := H.flow.zero p
  have hcs : c 0 ∈ e.source := by
    rw [hc0]
    exact hp
  have hcd : MDifferentiableAt RModel STModel c 0 := hc.contMDiffAt.mdifferentiableAt (by simp)
  have hjet := (chronologyActualForwardChartJet c p 0 hcd hcs).1
  change HasDerivAt (e ∘ c)
    (mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (c 0) (velocity c 0)) 0 at hjet
  have hvel : velocity c 0 = H.T (c 0) := hgen 0
  rw [hvel,hc0] at hjet
  have hslice : (fun t : ℝ => H.actualFlowboxWritten x (t,z)) = e ∘ c := by
    funext t
    change e (H.flow.eval t (e.symm z)) = e (H.flow.eval t p)
    rw [show e.symm z = p from e.left_inv hp]
  have ht : HasDerivAt (fun t : ℝ => H.actualFlowboxWritten x (t,z))
      (H.actualFlowboxChartVelocity x) 0 := by
    rw [hslice]
    exact hjet
  have hs : ∀ᶠ y in nhds z, H.actualFlowboxWritten x (0,y) = y := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hz] with y hy
    change e (H.flow.eval 0 (e.symm y)) = y
    rw [H.flow.zero]
    exact e.right_inv hy
  exact ⟨hsm.contDiffAt (hU.mem_nhds h0), hdiff.hasFDerivAt,
    actualFlowboxWritten_fderiv _ z _ hdiff ht hs⟩

noncomputable def ClassificationInput.actualFlowboxMap
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (i : Fin 4)
    (a : ℝ × (actualFlowboxCoordinate i).ker) : SpaceTimeModel :=
  H.actualFlowboxWritten x (a.1, extChartAt STModel x.val x.val + (a.2 : SpaceTimeModel))

theorem ClassificationInput.actualFlowboxMap_hasFDerivAt
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (i : Fin 4)
    (hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0) :
    ContDiffAt ℝ 1 (H.actualFlowboxMap x i) 0 ∧
      HasFDerivAt (H.actualFlowboxMap x i) (H.actualFlowboxChartPivot x i hi).toContinuousLinearMap 0 := by
  let L := (actualFlowboxCoordinate i).ker
  let z : SpaceTimeModel := extChartAt STModel x.val x.val
  let J : (ℝ × L) →L[ℝ] (ℝ × SpaceTimeModel) :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap L.subtypeL
  let A : ℝ × L → ℝ × SpaceTimeModel := fun a => ((0:ℝ),z) + J a
  let G := H.actualFlowboxWritten x
  let D := fderiv ℝ G ((0:ℝ),z)
  have hz : A 0 = ((0:ℝ),z) := by
    change ((0:ℝ),z) + J 0 = ((0:ℝ),z)
    rw [map_zero,add_zero]
  have hG := H.actualFlowboxWritten_hasFDerivAt x
  have h0 : HasFDerivAt G D (A 0) := by
    rw [hz]
    exact hG.2.1
  have hGc : ContDiffAt ℝ 1 G (A 0) := by
    rw [hz]
    exact hG.1
  have hA : HasFDerivAt A J 0 := J.hasFDerivAt.const_add _
  have hAc : ContDiffAt ℝ 1 A 0 :=
    (contDiff_const.add J.contDiff).contDiffAt
  have hmap : G ∘ A = H.actualFlowboxMap x i := by
    funext a
    change G ((0:ℝ)+a.1,z+(a.2 : SpaceTimeModel)) = G (a.1,z+(a.2 : SpaceTimeModel))
    rw [zero_add]
  have hL : D.comp J = (H.actualFlowboxChartPivot x i hi).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    rintro ⟨t,v⟩
    change D (t,(v : SpaceTimeModel)) = t • H.actualFlowboxChartVelocity x + (v : SpaceTimeModel)
    exact hG.2.2 t v
  have hcomp := h0.comp (0 : ℝ × L) hA
  have hc := hGc.comp (0 : ℝ × L) hAc
  rw [hmap] at hc
  rw [hmap,hL] at hcomp
  exact ⟨hc,hcomp⟩

end EMClassification

#print axioms EMClassification.actualFlowboxWritten_fderiv
#print axioms EMClassification.ClassificationInput.actualFlowboxWritten
#print axioms EMClassification.ClassificationInput.actualFlowboxWritten_hasFDerivAt
#print axioms EMClassification.ClassificationInput.actualFlowboxMap
#print axioms EMClassification.ClassificationInput.actualFlowboxMap_hasFDerivAt
