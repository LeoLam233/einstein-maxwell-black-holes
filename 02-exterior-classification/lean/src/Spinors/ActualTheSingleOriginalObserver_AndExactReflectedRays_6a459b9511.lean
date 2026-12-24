import integration_tod3.SpinActualTheObservedTransportSquareOnEitherHalfIsTheSameMeasurableOriginalSpinAmplitudeDefect
import integration_tod3.SpinActualTheReflectedDistinguishedRaysKeepTheirOneTrueOriginalEPlusCoefficientOnTheSamePhysicalDouble

/-! A joint native output for the doubled weighted Dirac argument.
The two chart families, scalar residuals and marked ray witnesses are
generated from one original E₊ observer and its true metric image.
No second physical field, ray lower bound, or residual is assumed. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic SpinClifford SpinWeak SwitchedFlux
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8200000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  {A : ActualSpatialMetricAtlas M} {D : ActualSpinEndHeightCover M I}

theorem actual_spin_the_true_reflection_image_is_exactly_its_true_preimage
    (ρ : M≃ₜ M) (inv : ∀ x,ρ (ρ x)=x) (U : Set M) : ρ '' U=ρ ⁻¹' U := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change ρ (ρ y)∈U
    rwa [inv]
  · intro xU
    exact ⟨ρ x,xU,inv x⟩

theorem actual_the_same_original_observer_and_its_genuine_image_give_the_entire_two_open_half_Dirac_transport_book
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (smooth : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (ρ : M≃ₜ M) (H : ActualNativeSpatialIsometry A ρ) (inv : ∀ x,ρ (ρ x)=x)
    (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (sy : ∀ p y,y∈(A.chart p).target→∀ i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀ p y,y∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (ht : ∀ x,D.height (ρ x)=D.height x)
    (C : ActualMarkedOneSidedRays (A:=A) D U
      (actualOriginalNativeTransportEPlusOnTheChosenHalf A (Homeomorph.refl M) U Uo E Z) Y μ) :
    let η := fun k : Bool=>if k then ρ else Homeomorph.refl M
    let W := fun k=>η k ⁻¹' U
    let B := fun k=>actualOriginalNativeTransportEPlusOnTheChosenHalf A (η k) U Uo E Z
    (∀ k,IsOpen (W k)) ∧
    (∀ k p i,ContinuousOn (fun y=>B k p y i) (A.halfWrittenTarget (W k) p)) ∧
    (∀ k,Nonempty (ActualMarkedOneSidedRays (A:=A) D (W k) (B k) Y μ)) ∧
    ∀ (f : M→ℝ),restActualSpatialWrittenSmooth A f→
      let r := fun k=>actualOriginalHalfScalarZeroExtension (W k)
        (fun x=>actualPhysicalTransportSquare (fun y : U=>f (η k y.val)) E Z ⟨η k x.val,x.property⟩)
      (∀ k,Measurable (r k)) ∧
      ∀ k p y,y∈A.halfWrittenTarget (W k) p→
        r k ((A.chart p).symm y)=sq3 ((2:ℝ) • actualNativeFrameD (A.metric p) (f ∘ (A.chart p).symm) y-
          f ((A.chart p).symm y) • B k p y) := by
  intro η W B
  have Hd (k : Bool) : ActualNativeSpatialIsometry A (η k) := by
    cases k
    · exact actual_identity_spatial_isometry_from_its_own_smooth_metric_transitions A smooth
    · exact H
  have Hi (k : Bool) (x : M) : η k (η k x)=x := by
    cases k
    · rfl
    · exact inv x
  refine ⟨(fun k=>Uo.preimage (η k).continuous),
    (fun k p i=>actual_original_native_EPlus_has_continuous_slots_on_the_one_chosen_open_half A (η k) (Hd k)
      (Hi k) U Uo E Z p i (sy p) (pos p)),?_,?_⟩
  · intro k
    cases k
    · exact ⟨C⟩
    · obtain ⟨C',_,_,_⟩ := actual_the_copy_distinguished_rays_are_automatically_the_true_original_rays_with_the_same_EPlus
        μ smooth ρ H inv U Uo E Z sy pos ht C
      have eq := actual_spin_the_true_reflection_image_is_exactly_its_true_preimage ρ inv U
      change Nonempty (ActualMarkedOneSidedRays (A:=A) D (ρ ⁻¹' U)
        (actualOriginalNativeTransportEPlusOnTheChosenHalf A ρ U Uo E Z) Y μ)
      rw [←eq]
      exact ⟨C'⟩
  · intro f fs r
    have eq (k : Bool) := actual_same_original_transport_square_on_the_chosen_open_half_reads_the_native_observed_spin_amplitude
      A (η k) (Hd k) (Hi k) U Uo E Z sy pos f fs
    exact ⟨(fun k=>(eq k).1),fun k=>(eq k).2⟩

#print axioms actual_spin_the_true_reflection_image_is_exactly_its_true_preimage
#print axioms actual_the_same_original_observer_and_its_genuine_image_give_the_entire_two_open_half_Dirac_transport_book
end
end EMClassification.Tod3.SpinEnd
