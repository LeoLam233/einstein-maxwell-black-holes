import integration_tod3.SpinActualTheNativeElectricRayPairingOnlyNeedsTheTrueIsometricPushOfTheOriginalObserverVector

/-! The nonzero radial E₊ coefficient on the reflected distinguished
rays is transported from the exact original half. The coordinate
images of both vectors are differentiated through the same true
reflection. Continuity and transport are used only on the open halves. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic SpinClifford
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10400000

variable {M : Type*} [TopologicalSpace M]

theorem actual_original_spatial_observer_on_the_copy_is_the_actual_derivative_of_its_open_half_value
    (A : ActualSpatialMetricAtlas M)
    (smooth : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (ρ : M≃ₜ M) (H : ActualNativeSpatialIsometry A ρ) (inv : ∀ x,ρ (ρ x)=x)
    (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (V : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (p q x : M) (xu : x∈U) (xp : x∈(A.chart p).source) (xq : ρ x∈(A.chart q).source) :
    let T := A.chart q ∘ ρ ∘ (A.chart p).symm
    actualNativeOriginalSpatialObserverOnTheChosenHalf A ρ U Uo V q (A.chart q (ρ x))=
      fderiv ℝ T (A.chart p x)
        (actualNativeOriginalSpatialObserverOnTheChosenHalf A (Homeomorph.refl M) U Uo V p (A.chart p x)) := by
  intro T
  let C := A.restrictOpen U Uo
  let X : U := ⟨x,xu⟩
  let e := A.chart x
  let z := e x
  let t := A.transition x p
  let G := A.chart q ∘ ρ ∘ e.symm
  have xs : x∈e.source := A.memSource x
  have ptx : (A.chart p).symm (A.chart p x)=x := (A.chart p).left_inv xp
  have qtx : (A.chart q).symm (A.chart q (ρ x))=ρ x := (A.chart q).left_inv xq
  have iu : (Homeomorph.refl M) ((A.chart p).symm (A.chart p x))∈U := by
    change (A.chart p).symm (A.chart p x)∈U
    rwa [ptx]
  have ix : (Homeomorph.refl M) ((A.chart p).symm (A.chart p x))∈(A.chart X.val).source := by
    change (A.chart p).symm (A.chart p x)∈e.source
    rwa [ptx]
  have ru : ρ ((A.chart q).symm (A.chart q (ρ x)))∈U := by rwa [qtx,inv]
  have rx : ρ ((A.chart q).symm (A.chart q (ρ x)))∈(A.chart X.val).source := by rwa [qtx,inv]
  have prior : actualNativeOriginalSpatialObserverOnTheChosenHalf A (Homeomorph.refl M) U Uo V p (A.chart p x)=
      fderiv ℝ t z (V.vector X (C.chart X X)) := by
    have h := actual_native_observer_transports_the_one_original_vector_from_any_true_overlapping_room
      A (Homeomorph.refl M) (actual_identity_spatial_isometry_from_its_own_smooth_metric_transitions A smooth)
      (fun _=>rfl) U Uo V p X (A.chart p x) ((A.chart p).map_source xp) iu ix
    have idWritten : t=(A.chart p ∘ (A.chart X.val).symm) := by
      funext a
      rfl
    rw [idWritten]
    simpa only [Homeomorph.refl_apply,ptx,Function.id_comp,id_eq,z,C] using h
  have copy : actualNativeOriginalSpatialObserverOnTheChosenHalf A ρ U Uo V q (A.chart q (ρ x))=
      fderiv ℝ G z (V.vector X (C.chart X X)) := by
    have h := actual_native_observer_transports_the_one_original_vector_from_any_true_overlapping_room
      A ρ H inv U Uo V q X (A.chart q (ρ x)) ((A.chart q).map_source xq) ru rx
    simpa only [qtx,inv x,G,z,C] using h
  have tz : t z=A.chart p x := A.transition_reads xs
  have tg : T ∘ t=ᶠ[𝓝 z] G := by
    apply (SwitchedFlux.actual_spatialAtlas_local_written_overlap A x p x ⟨xs,xp⟩).mono
    intro a ha
    change A.chart q (ρ ((A.chart p).symm (A.chart p (e.symm a))))=A.chart q (ρ (e.symm a))
    rw [(A.chart p).left_inv ha.2.2]
  have td : DifferentiableAt ℝ t z := A.transitionDiff x p x ⟨xs,xp⟩
  have Td : DifferentiableAt ℝ T (t z) := tz.symm ▸ H.actual_written_regular p q x xp xq
  rw [copy,prior,←tg.fderiv_eq,fderiv_comp _ Td td,ContinuousLinearMap.comp_apply,tz]

theorem actual_the_chosen_copy_preserves_the_exact_native_original_EPlus_ray_coefficient
    (A : ActualSpatialMetricAtlas M)
    (smooth : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (ρ : M≃ₜ M) (H : ActualNativeSpatialIsometry A ρ) (inv : ∀ x,ρ (ρ x)=x)
    (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (sy : ∀ p y,y∈(A.chart p).target→∀ i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀ p y,y∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (p q x : M) (xu : x∈U) (xp : x∈(A.chart p).source) (xq : ρ x∈(A.chart q).source)
    (w : SpaceModel) :
    let T := A.chart q ∘ ρ ∘ (A.chart p).symm
    let y := A.chart p x
    actualNativeElectricCoefficient (A.metric q) (actualOriginalNativeTransportEPlusOnTheChosenHalf A ρ U Uo E Z q)
      (A.chart q (ρ x)) (fderiv ℝ T y w)=
    actualNativeElectricCoefficient (A.metric p)
      (actualOriginalNativeTransportEPlusOnTheChosenHalf A (Homeomorph.refl M) U Uo E Z p) y w := by
  intro T y
  let D := fderiv ℝ T y
  let P := actualNativeOriginalSpatialObserverOnTheChosenHalf A (Homeomorph.refl M) U Uo E p y
  let Q := actualNativeOriginalSpatialObserverOnTheChosenHalf A (Homeomorph.refl M) U Uo Z p y
  let V : SpaceModel := P-(1/2:ℝ) • Q
  have yt : y∈(A.chart p).target := (A.chart p).map_source xp
  have s : T y=A.chart q (ρ x) := by
    change A.chart q (ρ ((A.chart p).symm (A.chart p x)))=_
    rw [(A.chart p).left_inv xp]
  have tt : T y∈(A.chart q).target := s.symm ▸ (A.chart q).map_source xq
  let E₀ := actualOriginalNativeTransportEPlusOnTheChosenHalf A (Homeomorph.refl M) U Uo E Z p
  let E₁ := actualOriginalNativeTransportEPlusOnTheChosenHalf A ρ U Uo E Z q
  have r : E₀ y=(actualSpinCoframe (A.metric p y)).mulVec V.ofLp := rfl
  have r' : E₁ (T y)=(actualSpinCoframe (A.metric q (T y))).mulVec (D V).ofLp := by
    rw [s]
    unfold E₁ actualOriginalNativeTransportEPlusOnTheChosenHalf
    rw [actual_original_spatial_observer_on_the_copy_is_the_actual_derivative_of_its_open_half_value
        A smooth ρ H inv U Uo E p q x xu xp xq,
      actual_original_spatial_observer_on_the_copy_is_the_actual_derivative_of_its_open_half_value
        A smooth ρ H inv U Uo Z p q x xu xp xq]
    change _=(actualSpinCoframe (A.metric q (A.chart q (ρ x)))).mulVec (D (P-(1/2:ℝ) • Q)).ofLp
    rw [map_sub,map_smul]
  have R := actual_native_electric_pairing_agrees_when_both_vectors_are_pushed_by_the_same_physical_isometry
    (A.metric p) (A.metric q) T y V w (sy p y yt) (sy q _ tt) (pos p y yt) (pos q _ tt)
    (H.chartMetric p q x xp xq) E₀ E₁ r r'
  rwa [s] at R

variable {I : Type*} [Fintype I] [ChartedSpace SpaceModel M]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]

theorem actual_the_copy_distinguished_rays_are_automatically_the_true_original_rays_with_the_same_EPlus
    {A : ActualSpatialMetricAtlas M} {D : ActualSpinEndHeightCover M I}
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
    ∃ C' : ActualMarkedOneSidedRays (A:=A) D (ρ '' U)
      (actualOriginalNativeTransportEPlusOnTheChosenHalf A ρ U Uo E Z) Y μ,
      C'.s₀=C.s₀ ∧ C'.map=ρ ∘ C.map ∧ C'.electric=C.electric :=
  C.actual_reflected_same_height_and_coefficient_rays μ ρ H ht
    (actualOriginalNativeTransportEPlusOnTheChosenHalf A ρ U Uo E Z)
    (actual_the_chosen_copy_preserves_the_exact_native_original_EPlus_ray_coefficient A smooth ρ H inv U Uo E Z sy pos)

#print axioms actual_identity_spatial_isometry_from_its_own_smooth_metric_transitions
#print axioms actual_original_spatial_observer_on_the_copy_is_the_actual_derivative_of_its_open_half_value
#print axioms actual_the_chosen_copy_preserves_the_exact_native_original_EPlus_ray_coefficient
#print axioms actual_the_copy_distinguished_rays_are_automatically_the_true_original_rays_with_the_same_EPlus
end
end EMClassification.Tod3.SpinEnd
