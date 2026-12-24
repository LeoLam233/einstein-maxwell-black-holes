import TOD4_LOCAL_ACTUAL_ELECTRIC_R3
import TOD4_PHYSICAL_GERM_GLUE_R3
import TOD4_ORIGINAL_PRIMITIVE_STATIONARY_R2

/-! The original electric potential, with a single scalar on the true
standard DOC. No assumption on periods after the parameter change, nor
any restriction to a timelike-Killing subdomain. -/
namespace EMClassification.Tod4
open Set
open scoped Manifold
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actualGlobalElectricPrimitive
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃ f : M → ℝ, ∀ x ∈ H.outside, HasMFDerivAt STModel RModel f x (H.F x (H.T x)) := by
  let _ : LocallyPathConnectedSpace H.outside := actualOutside_locallyPathConnected H
  let _ : SimplyConnectedSpace H.outside := H.actualOutside_simplyConnected
  obtain ⟨b⟩ : Nonempty H.outside := inferInstance
  exact actualGlobalPrimitive_of_local H.outside H.actualOutside_isOpen b
    (fun x => H.F x (H.T x))
    (fun x hx => actualElectricPrimitive_near H H.outside H.actualOutside_isOpen x hx)

theorem actualGlobalElectricPrimitive_stationary
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃ f : M → ℝ, (∀ x ∈ H.outside, HasMFDerivAt STModel RModel f x (H.F x (H.T x))) ∧
      ∀ x ∈ H.outside, ∀ t : ℝ, f (H.flow.eval t x) = f x := by
  obtain ⟨f,hf⟩ := actualGlobalElectricPrimitive H
  exact ⟨f,hf,fun x hx t => originalPrimitive_stationary H H.F H.F_alt H.outside H.outside_stationary f hf x hx t⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGlobalElectricPrimitive
#print axioms EMClassification.Tod4.actualGlobalElectricPrimitive_stationary
