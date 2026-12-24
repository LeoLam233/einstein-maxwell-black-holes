import DOC_ACTUAL_CUT_PROJECTION_PROPER
import DOC_ACTUAL_TAIL_ORBIT_CUT

open Set
open scoped Manifold ContDiff
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualFarOrbitProjection_staysIn
    (H : ClassificationInput (M:=M) (S:=S)) (x : SpaceModel) (hx : H.R < ‖x‖) :
    let p := H.originalTailStationaryLine (H.selectedEnd.ι x) ⟨x,hx,rfl⟩ 0
    let z : H.cutInExterior := ⟨p,(H.actualTailOrbitUniqueCut x hx).1⟩
    let π : H.cutInExterior → OrbitSpace H.flow H.outside :=
      fun u => H.actualOrbitProjection u.val
    ∀ O : Set H.cutInExterior, IsOpen O → z ∈ O →
      ∃ V : Set (OrbitSpace H.flow H.outside), IsOpen V ∧ π z ∈ V ∧ π ⁻¹' V ⊆ O := by
  let C := H.cutInExterior
  let p := H.originalTailStationaryLine (H.selectedEnd.ι x) ⟨x,hx,rfl⟩ 0
  let z : C := ⟨p,(H.actualTailOrbitUniqueCut x hx).1⟩
  let π : C → OrbitSpace H.flow H.outside := fun u => H.actualOrbitProjection u.val
  have proper : IsProperMap π :=
    H.actualClosedCutProjection_proper C H.cutInExterior_closed (fun _ hp => hp)
  change ∀ O : Set C, IsOpen O → z ∈ O →
    ∃ V : Set (OrbitSpace H.flow H.outside), IsOpen V ∧ π z ∈ V ∧ π ⁻¹' V ⊆ O
  intro O hO hz
  let V := (π '' Oᶜ)ᶜ
  refine ⟨V,(proper.isClosedMap Oᶜ hO.isClosed_compl).isOpen_compl,?_,?_⟩
  · change π z ∉ π '' Oᶜ
    rintro ⟨u,hu,he⟩
    have eq : u = z := Subtype.ext ((H.actualTailOrbitUniqueCut x hx).2 u.val u.property he)
    exact hu (by rw [eq]; exact hz)
  · intro u hu
    by_contra hn
    exact hu ⟨u,hn,rfl⟩

end EMClassification

#print axioms EMClassification.ClassificationInput.actualFarOrbitProjection_staysIn
