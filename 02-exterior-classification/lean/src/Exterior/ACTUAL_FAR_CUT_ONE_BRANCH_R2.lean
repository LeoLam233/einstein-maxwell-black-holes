import DOC_ACTUAL_CUT_PROJECTION_LOCAL_OPEN_BRANCH
import DOC_ACTUAL_FAR_ORBIT_PROJECTION_NEAR_R2

open Set
open scoped Manifold ContDiff Topology
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualFarCutOneBranch
    (H : ClassificationInput (M:=M) (S:=S)) (x : SpaceModel) (hx : H.R < ‖x‖) :
    let p := H.originalTailStationaryLine (H.selectedEnd.ι x) ⟨x,hx,rfl⟩ 0
    ∃ V : Set (OrbitSpace H.flow H.outside), IsOpen V ∧ H.actualOrbitProjection p ∈ V ∧
      ∀ q ∈ V, ∃! u : H.cutInExterior, H.actualOrbitProjection u.val = q := by
  let C := H.cutInExterior
  let j := H.cut.inclusion
  let a := H.selectedEnd.cutChart x
  let y := H.selectedEnd.ι x
  let p := H.originalTailStationaryLine y ⟨x,hx,rfl⟩ 0
  let π := H.actualOrbitProjection
  have hp : p.val = y := H.flow.zero y
  have hj : j a = y := (H.selectedEnd.sameCut (H.beyond_original_radius.trans hx)).symm
  have out : j a ∈ H.outside := by
    rw [hj,← hp]
    exact p.property
  have hTime : FutureTimelike H.g H.timeDirection (j a) (H.T (j a)) := by
    rw [hj]
    exact H.future_tail x hx
  obtain ⟨ψ,read,U,hU,hUa,inside,hIm,hInj⟩ := H.actualCutProjection_localOpenBranch a out hTime
  let f := ψ ∘ j
  have hTop : (inferInstance : TopologicalSpace S) =
      TopologicalSpace.induced j (inferInstance : TopologicalSpace M) :=
    H.cut.embedding.isInducing.eq_induced
  have hU' : @IsOpen S (TopologicalSpace.induced j (inferInstance : TopologicalSpace M)) U := by
    rw [← hTop]
    exact hU
  obtain ⟨A,hA,hAU⟩ := isOpen_induced_iff.mp hU'
  let O : Set C := (fun z : C => z.val.val) ⁻¹' A
  have hO : IsOpen O := hA.preimage (continuous_subtype_val.comp continuous_subtype_val)
  let z : C := ⟨p,(H.actualTailOrbitUniqueCut x hx).1⟩
  have hzO : z ∈ O := by
    change p.val ∈ A
    rw [hp,← hj]
    change a ∈ j ⁻¹' A
    rw [hAU]
    exact hUa
  obtain ⟨V,hV,hpV,small⟩ := H.actualFarOrbitProjection_staysIn x hx O hO hzO
  have haπ : f a = π p := by
    change ψ (j a) = π p
    rw [hj,← hp]
    exact read p
  refine ⟨(f '' U) ∩ V,hIm.inter hV,⟨⟨a,hUa,haπ⟩,hpV⟩,?_⟩
  rintro q ⟨⟨b,hb,hbq⟩,hqV⟩
  let u : C := ⟨⟨j b,inside hb⟩,⟨b,rfl⟩⟩
  refine ⟨u,(read u.val).symm.trans hbq,?_⟩
  intro w hw
  have hwπ : H.actualOrbitProjection w.val ∈ V := by rw [hw]; exact hqV
  have hwO : w ∈ O := small hwπ
  have hr : w.val.val ∈ range j := w.property
  obtain ⟨c,hc⟩ := hr
  have hcU : c ∈ U := by
    have hcA : j c ∈ A := by rw [hc]; exact hwO
    rw [← hAU]
    exact hcA
  have hfc : f c = q := by
    change ψ (j c) = q
    rw [hc]
    exact (read w.val).trans hw
  have cb : c = b := hInj hcU hb (hfc.trans hbq.symm)
  exact Subtype.ext (Subtype.ext (hc.symm.trans (congrArg j cb)))

end EMClassification

#print axioms EMClassification.ClassificationInput.actualFarCutOneBranch
