import TOD4_TOD5_S1_ACTUAL_SAME_SOURCE_OVERLAP_FORCES_AGREEMENT_OF_TRUE_LOCAL_PROJECTION_INVERSES
import TOD4_S1_ACTUAL_LSC_VALUE_PHYSICAL_ZERO_EXTENSION_IN_NATIVE_SMOOTHER_R2

open Set Filter Function Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The nonnegative rough value on the source thickening
gives a bounded physical LSC representative in each genuine
inverse room. It need not descend through the projection
globally, and values off the room cannot enter that reading. -/
theorem actualS1_source_rough_value_admits_bounded_true_lsc_inverse_room_read
    {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] (U : Set X) (h : U→ℝ)
    (hs : LowerSemicontinuous h) (D : ℝ) (D0 : 0≤D) (bound : ∀ x,0≤h x ∧ h x≤D)
    (A : OpenPartialHomeomorph X M) (AU : A.source⊆U) :
    ∃ w : M→ℝ,LowerSemicontinuous w ∧ (∀ y,0≤w y ∧ w y≤D) ∧
      ∀ y : A.target,w y.val=h ⟨A.symm y.val,AU (A.map_target y.property)⟩ := by
  classical
  let e : A.target→U := fun y=>⟨A.symm y.val,AU (A.map_target y.property)⟩
  let k := h∘e
  have c : Continuous e := (continuousOn_iff_continuous_domRestrict.mp A.continuousOn_symm).subtype_mk _
  have ls : LowerSemicontinuous k := fun x a A=>c.continuousAt.tendsto.eventually (hs (e x) a A)
  let w := actualS1ValueZeroOff A.target k
  refine ⟨w,actualS1_same_nonnegative_path_value_zero_extension_is_lsc _ A.open_target
    k ls (fun y=>(bound (e y)).1),?_,?_⟩
  · intro y
    by_cases Y : y∈A.target
    · simpa only [w,actualS1ValueZeroOff,dite_eq_left Y,k,Function.comp_apply] using bound (e ⟨y,Y⟩)
    · simpa only [w,actualS1ValueZeroOff,dite_eq_right Y] using And.intro (le_rfl : (0:ℝ)≤0) D0
  · intro y
    simp only [w,actualS1ValueZeroOff,dite_eq_left y.property,k,Function.comp_apply,e]

/-- A common supported physical radial displacement has the
same weighted rough value in two true inverse rooms meeting
at the same source event. The equality is pointwise on the
nonzero support before integration. -/
theorem actualS1_source_rough_value_keeps_one_physical_radial_mean_in_overlapping_inverse_rooms
    {X M Z : Type*} [TopologicalSpace X] [TopologicalSpace M] [MeasurableSpace Z]
    (π : X→M) (U : Set X) (h : U→ℝ) (A B : OpenPartialHomeomorph X M) (x : X)
    (X : x∈A.source∩B.source) (Aπ : EqOn π A A.source) (Bπ : EqOn π B B.source)
    (AU : A.source⊆U) (BU : B.source⊆U)
    (wA wB : M→ℝ)
    (rA : ∀ y : A.target,wA y.val=h ⟨A.symm y.val,AU (A.map_target y.property)⟩)
    (rB : ∀ y : B.target,wB y.val=h ⟨B.symm y.val,BU (B.map_target y.property)⟩) :
    ∃ O : Set M,IsOpen O ∧ π x∈O ∧
      ∀ (μ : Measure Z) (ρ : Z→ℝ) (φ : Z→M),
        (∀ᵐ z ∂μ,ρ z≠0→φ z∈O) →
        (∫ z,ρ z*wA (φ z) ∂μ)=(∫ z,ρ z*wB (φ z) ∂μ) := by
  obtain ⟨O,Oo,OX,T,_,E⟩ := actualS1_two_inverse_rooms_agree_in_the_same_source_overlap π A B x X Aπ Bπ
  refine ⟨O,Oo,OX,fun μ ρ φ H=>integral_congr_ae ?_⟩
  filter_upwards [H] with z Z
  by_cases N : ρ z=0
  · rw [N,zero_mul,zero_mul]
  · have Y := Z N
    have YA := (T Y).1
    have YB := (T Y).2
    rw [rA ⟨φ z,YA⟩,rB ⟨φ z,YB⟩]
    exact congrArg (fun t : U=>ρ z*h t) (Subtype.ext (E Y))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_source_rough_value_admits_bounded_true_lsc_inverse_room_read
#print axioms EMClassification.Tod4.actualS1_source_rough_value_keeps_one_physical_radial_mean_in_overlapping_inverse_rooms
