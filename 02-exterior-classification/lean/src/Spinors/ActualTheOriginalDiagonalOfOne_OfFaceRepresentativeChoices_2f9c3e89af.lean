import integration_tod3.SpinActualTheTwoRegularizedSpinAmplitudesAndOneOriginalMaxwellCurrentBuildTheirCanonicalInteriorFluxBooks

/-! The ambient point functions used to phrase the two compact weak
laws are read from the original physical divergence fields on their
true open domain. Arbitrary placeholder choices on the complement
do not enter either switched current, or its canonical intrinsic
divergence and genuine interior Stokes windows. This lets each face
chart use its own original one-sided representative. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic SwitchedFlux
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7700000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def actualSpinOriginalDiagonalVectorWithOneSidedFace
    (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (V : RestActualSpatialDivergenceField (A.restrictOpen U Uo)) (face : M→SpaceModel) : M→SpaceModel := by
  classical
  exact fun x=>if h : x∈U then V.vector ⟨x,h⟩ ((A.restrictOpen U Uo).chart ⟨x,h⟩ ⟨x,h⟩) else face x

theorem actual_spin_the_ambient_point_function_reads_the_actual_original_Maxwell_vector_on_its_own_native_frame_diagonal
    (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (V : RestActualSpatialDivergenceField (A.restrictOpen U Uo)) (face : M→SpaceModel) (x : U) :
    actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo V face x.val=V.vector x ((A.restrictOpen U Uo).chart x x) := by
  unfold actualSpinOriginalDiagonalVectorWithOneSidedFace
  exact dite_eq_left x.property

omit [TopologicalSpace M] in
theorem actual_spin_both_true_original_switched_currents_ignore_all_ambient_field_choices_off_the_open_original_side
    (U : Set M) (ρ : M→M) (v t t' : M→ℝ) (E Z E' Z' : M→SpaceModel)
    (tc : EqOn t t' U) (ec : EqOn E E' U) (zc : EqOn Z Z' U) (k : Bool) :
    actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ k v t E Z=
      actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ k v t' E' Z' := by
  funext x
  by_cases h : x∈U
  · simp only [actualSpinPhysicalOriginalHalfSwitchedCurrent,ite_eq_left h,tc h,ec h,zc h]
  · simp only [actualSpinPhysicalOriginalHalfSwitchedCurrent,ite_eq_right h]

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem actual_spin_original_canonical_divergence_and_interior_Stokes_books_are_paid_by_the_actual_two_fields_with_no_ambient_Maxwell_registration
    (F : ActualC30RMarkedSpinLift A) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (ρ : M→M) (v t : M→ℝ) (e z : M→SpaceModel) :
    let C := A.restrictOpen U Uo
    let u := fun (k : Bool) (x : U)=>if k then v (ρ x.val) else v x.val
    let w := fun (k : Bool) (x : U)=>if k then v x.val else v (ρ x.val)
    let h := fun x : U=>t x.val
    ∀ (vs : ∀ k,restActualSpatialWrittenSmooth C (u k))
      (ws : ∀ k,restActualSpatialWrittenSmooth C (w k))
      (ts : restActualSpatialWrittenSmooth C h)
      (E Z : RestActualSpatialDivergenceField C)
      (tr : ∀ p q x,x∈(C.chart p).source∩(C.chart q).source→
        ContDiffAt ℝ 2 (C.transition p q) (C.chart p x)),
    let e' := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo E e
    let z' := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo Z z
    let sy : ∀ p y,y∈(C.chart p).target→(C.metric p y).transpose=C.metric p y :=
      fun p y hy=>by
        have sub : (C.chart p).target⊆(A.chart p.val).target := by
          change (A.restrictOpenChart U Uo p).target⊆_
          rw [A.restrictOpenChart_target]
          exact inter_subset_left
        have g := F.coframeMetric p.val y (sub hy)
        change (A.metric p.val y).transpose=A.metric p.val y
        rw [←g,Matrix.transpose_mul,Matrix.transpose_transpose]
    let W := fun k=>actualPairedWrittenPhysicalSwitch (u k) (w k) h (vs k) (ws k) ts E Z sy tr
    let j := fun k=>actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ k v t e' z'
    ∃ d : Bool→M→ℝ,(∀ k,Measurable (d k)) ∧ (∀ k x,x∉U→d k x=0) ∧
      (∀ k (x : U),d k x.val=(W k).readIntrinsic x) ∧
      ∀ k x,x∈U→Nonempty (ActualOriginalInteriorSwitchWindow A (d k) (j k) x) := by
  intro C u w h vs ws ts E Z tr e' z' sy W j
  exact actual_spin_the_canonical_interior_switched_densities_for_both_orders_use_only_the_one_original_maxwell_book
    A F U Uo ρ v t e' z' vs ws ts E Z
    (fun x=>(actual_spin_the_ambient_point_function_reads_the_actual_original_Maxwell_vector_on_its_own_native_frame_diagonal U Uo E e x).symm)
    (fun x=>(actual_spin_the_ambient_point_function_reads_the_actual_original_Maxwell_vector_on_its_own_native_frame_diagonal U Uo Z z x).symm) tr

#print axioms actual_spin_the_ambient_point_function_reads_the_actual_original_Maxwell_vector_on_its_own_native_frame_diagonal
#print axioms actual_spin_both_true_original_switched_currents_ignore_all_ambient_field_choices_off_the_open_original_side
#print axioms actual_spin_original_canonical_divergence_and_interior_Stokes_books_are_paid_by_the_actual_two_fields_with_no_ambient_Maxwell_registration
end
end EMClassification.Tod3.SpinEnd
