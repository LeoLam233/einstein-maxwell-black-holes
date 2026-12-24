import TOD4_TOD5_S1_ACTUAL_ONE_FINITE_SMOOTH_PARTITION_RETAINS_EACH_REFINED_MOLLIFIER_RECEIVING_ROOM_OF_THE_TRUE_SHORT_ATLAS_R3
import TOD4_TOD5_S1_ACTUAL_ONE_FINITE_NATIVE_BLEND_PICKS_ACCURACY_AFTER_THE_REAL_CONE_MARGINS_AND_FIXES_THE_OLD_ANNULUS

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff
noncomputable section

/-- The physical transitions live in the ambient short
quotient, whereas the partition lives on its open smooth
span. The actual inverses agree on the receiving target.
The written derivative transported in the ambient rooms
is therefore exactly the derivative of the donor in the
finite manifold blend. -/
theorem actualS1_the_atlas_restriction_inherits_the_exact_original_written_germ_and_derivative
    {Q : Type*} [TopologicalSpace Q] (O : Set Q)
    (e : OpenPartialHomeomorph Q SpaceModel) (f : OpenPartialHomeomorph O SpaceModel)
    (src : f.source⊆(Subtype.val : O→Q) ⁻¹' e.source)
    (read : ∀ q∈f.source,f q=e q.val)
    (u : O→ℝ) (v : Q→ℝ) (same : ∀ q : O,u q=v q.val)
    (x : SpaceModel) (X : x∈f.target) :
    e.symm x=(f.symm x).val ∧ u∘f.symm=ᶠ[𝓝 x]v∘e.symm ∧
      fderiv ℝ (u∘f.symm) x=fderiv ℝ (v∘e.symm) x ∧
      (DifferentiableAt ℝ (v∘e.symm) x→DifferentiableAt ℝ (u∘f.symm) x) := by
  have B (y : SpaceModel) (Y : y∈f.target) : e.symm y=(f.symm y).val := by
    let q := f.symm y
    have Q' : q∈f.source := f.map_target Y
    calc
      e.symm y=e.symm (f q) := congrArg e.symm (f.right_inv Y).symm
      _=e.symm (e q.val) := congrArg e.symm (read q Q')
      _=q.val := e.left_inv (src Q')
  have H : u∘f.symm=ᶠ[𝓝 x]v∘e.symm := by
    filter_upwards [f.open_target.eventually_mem X] with y Y
    change u (f.symm y)=v (e.symm y)
    rw [same (f.symm y),B y Y]
  exact ⟨B x X,H,H.fderiv_eq,fun D=>D.congr_of_eventuallyEq H⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_atlas_restriction_inherits_the_exact_original_written_germ_and_derivative
