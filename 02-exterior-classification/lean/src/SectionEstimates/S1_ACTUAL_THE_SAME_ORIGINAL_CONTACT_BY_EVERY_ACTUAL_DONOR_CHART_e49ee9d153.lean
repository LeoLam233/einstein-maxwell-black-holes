import TOD4_TOD5_S1_ACTUAL_THE_SAME_WRITTEN_WEAK_ROOM_PAYS_CLOSED_HEIGHT_BOUNDS_AND_A_WORKING_TUBE_AT_EVERY_REAL_CONTACT_R4
import TOD4_TOD5_S1_ACTUAL_ONE_AND_THE_SAME_SINH_DEFORMATION_PARAMETER_WORKS_IN_EVERY_TRUE_RECEIVING_ROOM_R2
namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
noncomputable section
variable {X : Type*} [TopologicalSpace X]

/-- A single scalar deformation of the true labelled weak graph.
It is defined on the closed visible screen itself. In particular
choosing a different physical clock chart cannot create a second
height for the same original cross-section. -/
def actualS1SameLabelledSinhHeight
    {Y : Type*} (τ₁ τ₂ : X→ℝ) (Γ : Y→X) (a ε : ℝ) (y : Y) : ℝ :=
  τ₁ (Γ y)-ε*Real.sinh (a*τ₂ (Γ y))

set_option maxHeartbeats 6000000 in
/-- The exact local native differential deformation represents the
very same global scalar height at every retained visible point
in its real original product. The exact first clock comes from
the original short flow, and the second value is measured on the
same copied label. -/
theorem actualS1_the_real_weak_contact_reads_one_single_signed_sinh_height_in_any_of_its_true_native_writers
    {U : Set X} {φ : ℝ×X→X} {r : ℝ} {A : ActualS1ShortLocalFlowData U φ r}
    (τ₁ τ₂ : X→ℝ)
    {D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))} {P F E : Set X}
    (K : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))) (Γ : K→U)
    (e : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel)
    (W : ActualS1ShortClosedWeakRoom U φ r A τ₁ id D P F E)
    (w : ℝ×SpaceModel→ℝ) (a ε : ℝ)
    (y : K) (Y : y.val∈closure D∩W.O) (Y' : y.val∈e.source)
    (same : Γ y=W.γ y.val) (J : W.h y.val∈W.J)
    (read : w (W.h y.val,e y.val)=τ₂ (W.f (W.h y.val) y.val)) :
    actualS1SameLabelledSinhHeight τ₁ τ₂ (Subtype.val∘Γ) a ε y =
      WedgeEdge.originalTemporalHeightDeformation (W.h∘e.symm) w a ε (e y.val) := by
  have ℓ : (Γ y).val=W.f (W.h y.val) y.val :=
    (congrArg Subtype.val same).trans (W.contact _ Y).1
  have t : τ₁ ((Γ y).val)=W.h y.val := by rw [ℓ]; exact (W.motion _ Y.2 _ J).2.1
  have w' : τ₂ ((Γ y).val)=w (W.h y.val,e y.val) := by rw [ℓ,read]
  unfold actualS1SameLabelledSinhHeight WedgeEdge.originalTemporalHeightDeformation
  change τ₁ ((Γ y).val)-ε*Real.sinh (a*τ₂ ((Γ y).val)) =
    W.h (e.symm (e y.val))-ε*Real.sinh (a*w (W.h (e.symm (e y.val)),e y.val))
  rw [t,w',e.left_inv Y']
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_real_weak_contact_reads_one_single_signed_sinh_height_in_any_of_its_true_native_writers
