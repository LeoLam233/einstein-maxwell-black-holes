import TOD4_TOD5_S1_ACTUAL_THE_SAME_ORIGINAL_CONTACT_DEFINES_ONE_SINH_HEIGHT_READ_BY_EVERY_ACTUAL_DONOR_CHART
namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
noncomputable section
variable {X : Type*} [TopologicalSpace X]

/-- The physical interpolation is a *single scalar height* on
the actual copied section. The cutoff is a scalar on its true
short-flow base; it is not reselected each time a working
product is changed. -/
def actualS1SameLabelledCutoffSinhHeight
    {Y : Type*} (τ₁ τ₂ : X→ℝ) (Γ : Y→X) (χ : Y→ℝ) (a ε : ℝ) (y : Y) : ℝ :=
  τ₁ (Γ y)-ε*(χ y*Real.sinh (a*τ₂ (Γ y)))

set_option maxHeartbeats 7600000 in
/-- Every physical writer reads the identical old Γ, both
clocks and the common base cutoff. Consequently the actual
old annulus is literally unmodified on its cutoff-zero germ,
while the true signed rim reads the original sinh deformation
on the cutoff-one germ. -/
theorem actualS1_the_same_true_base_cutoff_and_copied_clock_read_exactly_one_moved_height_and_keep_both_constant_germs
    {U : Set X} {φ : ℝ×X→X} {r : ℝ} {A : ActualS1ShortLocalFlowData U φ r}
    (τ₁ τ₂ : X→ℝ)
    {D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))} {P F E : Set X}
    (K : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))) (Γ : K→U)
    (e : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel)
    (W : ActualS1ShortClosedWeakRoom U φ r A τ₁ id D P F E)
    (w : ℝ×SpaceModel→ℝ) (a ε : ℝ)
    (y : K) (Y : y.val∈closure D∩W.O) (Y' : y.val∈e.source)
    (same : Γ y=W.γ y.val) (J : W.h y.val∈W.J)
    (read : w (W.h y.val,e y.val)=τ₂ (W.f (W.h y.val) y.val))
    (χ : Quotient (actualS1ShortLocalFlowSetoid U φ r A)→ℝ) :
    let u := W.h∘e.symm
    let x := e y.val
    let b := actualS1SameLabelledCutoffSinhHeight τ₁ τ₂ (Subtype.val∘Γ) (χ∘Subtype.val) a ε
    b y=u x-ε*((χ∘e.symm) x*Real.sinh (a*w (u x,x)))∧
      (χ y.val=0→b y=u x)∧
      (χ y.val=1→b y=WedgeEdge.originalTemporalHeightDeformation u w a ε x) := by
  intro u x b
  have l : (Γ y).val=W.f (W.h y.val) y.val :=
    (congrArg Subtype.val same).trans (W.contact _ Y).1
  have P₁ : τ₁ ((Γ y).val)=u x := by
    change τ₁ ((Γ y).val)=W.h (e.symm (e y.val))
    rw [e.left_inv Y',l]
    exact (W.motion _ Y.2 _ J).2.1
  have P₂ : τ₂ ((Γ y).val)=w (u x,x) := by
    change τ₂ ((Γ y).val)=w (W.h (e.symm (e y.val)),e y.val)
    rw [e.left_inv Y',l,read]
  have chi : (χ∘e.symm) x=χ y.val :=
    congrArg χ (e.left_inv Y')
  have b' : b y=u x-ε*((χ∘e.symm) x*Real.sinh (a*w (u x,x))) := by
    change τ₁ ((Γ y).val)-ε*(χ y.val*Real.sinh (a*τ₂ ((Γ y).val)))=_
    rw [P₁,P₂,chi]
  refine ⟨b',?_,?_⟩
  · intro Z
    rw [b',chi,Z,zero_mul,mul_zero,sub_zero]
  · intro O
    simp only [b',chi,O,one_mul,WedgeEdge.originalTemporalHeightDeformation]

/-- Multiplying by the actual [0,1]-valued base cutoff does
not spend the unused half of the native clock tube. The same
pointwise vertical estimate serves both the strictly old
annulus and the new inner shifted convolution. -/
theorem actualS1_the_true_base_cutoff_does_not_increase_the_signed_sinh_vertical_displacement
    (s t χ a ε : ℝ) (χ₀ : 0≤χ) (χ₁ : χ≤1) :
    |(s-ε*(χ*Real.sinh (a*t)))-s|≤|ε*Real.sinh (a*t)| := by
  rw [show (s-ε*(χ*Real.sinh (a*t)))-s = -(χ*(ε*Real.sinh (a*t))) by ring,
    abs_neg,abs_mul,abs_of_nonneg χ₀]
  exact mul_le_of_le_one_left (abs_nonneg _) χ₁

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_same_true_base_cutoff_and_copied_clock_read_exactly_one_moved_height_and_keep_both_constant_germs
#print axioms EMClassification.Tod4.actualS1_the_true_base_cutoff_does_not_increase_the_signed_sinh_vertical_displacement
