import integration_tod3.SpinActualTheOriginalDimensionalRadialLengthAndVolumeGiveTheSameStrictlyPositivePhysicalCoreMassForTheSingleGrowingSpinor
import integration_tod3.SpinActualTheObservedTransportSquareOnEitherHalfIsTheSameMeasurableOriginalSpinAmplitudeDefect
import integration_tod3.SpinActualOriginalAnnulusCoreWindows
import integration_tod3.SpinActualEachFixedOriginalGrowingSeedWithItsTrueGeometricRimProducesAllLocalDiracDataWithoutAssumingAnySpinorSequence

/-!
The original ADM polar shell anchors the very same growing sequence
used by the doubled book. The true unscaled metric price K_r is kept
in the radial derivative estimate; no rescaling of the metric or
introduction of a second candidate section occurs.
-/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic SpinClifford SpinWeak SwitchedFlux
  SpinCompactness SpinRegularization
open scoped Topology ContDiff Matrix Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [T2Space M] [LocallyCompactSpace M] {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_the_original_ADM_polar_shell_anchors_the_same_growing_double_sections_from_the_one_original_folded_transport_price
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sy : ∀ p y,y∈(A.chart p).target→∀ j k,A.metric p y j k=A.metric p y k j)
    (po : ∀ p y,y∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (C : ActualMarkedOneSidedRays (A:=A) D U
      (actualOriginalNativeTransportEPlusOnTheChosenHalf A (Homeomorph.refl M) U Uo E Z)
      GraphUnitSphere actualSpinAngularMeasure)
    (p : M) (i : I) (Cmap : C.map=actualMarkedPolarRayMap A p)
    (ψ₀ : ∀ x,F.PhysicalFiber x) (ψ : ℕ→(∀ x,F.PhysicalFiber x)) (Ψ : ∀ n,F.SmoothSection (ψ n))
    (Λ : M→ℝ)
    (tag : ∀ a,∀ᶠ t in atTop,C.map (a,t)∈D.tail i ∧ D.depth i (C.map (a,t))=t)
    (same : ∀ n,∀ᶠ x in D.markedEndFilter i,ψ n x=ψ₀ x)
    (seed : ∀ᶠ x in D.markedEndFilter i,F.squaredNorm (ψ₀ x)=(Λ x)^2)
    (Λlim : ∀ a,Tendsto (fun t=>Λ (C.map (a,t))*Real.exp (-t)) atTop (𝓝 1))
    (K₀ : ℝ) (Ed : ∀ a,IntegrableOn (fun t=>C.electric a t-1) (Ici C.s₀))
    (Eprice : ∀ a,(∫ t in Ici C.s₀,|C.electric a t-1|)≤K₀)
    (tail : ∀ y : SpaceModel,Real.exp C.s₀≤‖y‖→y∈A.halfWrittenTarget U p)
    (Kᵣ : ℝ) (kp : 0≤Kᵣ)
    (slots : ∀ y : SpaceModel,Real.exp C.s₀≤‖y‖→∀ j k,|(‖y‖^2 • A.metric p y) j k|≤Kᵣ)
    (electric : ∀ a t,C.s₀≤t→
      let y := actualSpinPolarLog (a,t)
      actualNativeElectricCoefficient (A.metric p)
        (actualOriginalNativeTransportEPlusOnTheChosenHalf A (Homeomorph.refl M) U Uo E Z p) y y=2*C.electric a t)
    (P : ℕ→M→ℝ) (Pol : ∀ n,IntegrableOn (P n) U A.volume)
    (Plim : Tendsto (fun n=>∫ x in U,P n x ∂A.volume) atTop (𝓝 0)) :
    let τ := actualOriginalGrowingTau D
    let f := fun n=>F.markedPhysicalSpinRegularizer (τ n) (ψ n)
    (∀ n (x : U),actualPhysicalTransportSquare (f n ∘ Subtype.val) E Z x≤150*P n x.val) →
    let K := actualRegisteredClosedLogAnnulus A p C.s₀
    IsCompact K ∧ K⊆U ∧ ∃ γ : ℝ,0<γ ∧
      ∀ᶠ n in atTop,γ≤F.actualGrowingCoreUnscaledL2 (A.volume.restrict K) (τ n) (ψ n) := by
  classical
  intro τ f price K
  let C₀ := A.restrictOpen U Uo
  let I₀ := Homeomorph.refl M
  let V := actualOriginalNativeTransportEPlusOnTheChosenHalf A I₀ U Uo E Z
  have identity : ActualNativeSpatialIsometry A I₀ :=
    actual_identity_spatial_isometry_from_its_own_smooth_metric_transitions A sm
  let q := fun n=>actualOriginalHalfScalarZeroExtension U
    (fun x : U=>actualPhysicalTransportSquare (f n ∘ Subtype.val) E Z x)
  have fs (n : ℕ) : restActualSpatialWrittenSmooth A (f n) :=
    (F.actual_marked_positive_regularizer_written_smooth (τ n) (ψ n)
      (actual_spin_the_original_growing_weight_is_smooth_in_the_same_physical_metric_coordinates D inverse n)
      (actual_spin_the_original_growing_weight_on_the_same_end_is_everywhere_positive D n) (Ψ n)).1
  have obs (n : ℕ) :=
    actual_same_original_transport_square_on_the_chosen_open_half_reads_the_native_observed_spin_amplitude
      A I₀ identity (fun _=>rfl) U Uo E Z sy po (f n) (fs n)
  have qm (n : ℕ) : Measurable (q n) := (obs n).1
  have qeq (n : ℕ) (x : U) : q n x.val=actualPhysicalTransportSquare (f n ∘ Subtype.val) E Z x :=
    dite_eq_left x.property
  have nn (n : ℕ) (x : M) (xu : x∈U) : 0≤q n x := by
    let u : U := ⟨x,xu⟩
    rw [show q n x=actualPhysicalTransportSquare (f n ∘ Subtype.val) E Z u from qeq n u]
    let a := (actualPhysicalTransportVector (f n ∘ Subtype.val) E Z u (C₀.chart u u)).ofLp
    change 0≤spinPhysicalQuadratic (C₀.metric u (C₀.chart u u)) a
    by_cases h : a=0
    · rw [h]
      simp [spinPhysicalQuadratic, Matrix.mulVec, dotProduct]
    · have e : C₀.chart u u=A.chart x x:=A.restrictOpenChart_apply U Uo u u
      change 0≤spinPhysicalQuadratic (A.metric x (C₀.chart u u)) a
      exact (congrArg (fun y:SpaceModel=>0≤spinPhysicalQuadratic (A.metric x y) a) e).mpr
        (po x _ ((A.chart x).map_source (A.memSource x)) a h).le
  have qI (n : ℕ) : IntegrableOn (q n) U A.volume :=
    ((Pol n).const_mul 150).mono' (qm n).aestronglyMeasurable
      ((ae_restrict_mem Uo.measurableSet).mono fun x hx=>by
        rw [Real.norm_of_nonneg (nn n x hx),show q n x=actualPhysicalTransportSquare (f n ∘ Subtype.val) E Z ⟨x,hx⟩ from qeq n ⟨x,hx⟩]
        exact price n ⟨x,hx⟩)
  have qL : Tendsto (fun n=>∫ x in U,q n x ∂A.volume) atTop (𝓝 0) := by
    let upper : ℕ→ℝ:=fun n=>∫ x in U,(150:ℝ)*P n x ∂A.volume
    have ep : upper=(fun n=>150*(∫ x in U,P n x ∂A.volume)) := by
      funext n
      change (∫ x in U,(150:ℝ)*P n x ∂A.volume)=150*(∫ x in U,P n x ∂A.volume)
      rw [integral_const_mul]
    have upperLim : Tendsto upper atTop (𝓝 (0:ℝ)) := by
      rw [ep]
      simpa only [mul_zero] using Plim.const_mul (150:ℝ)
    have below : ∀ᶠ n in (atTop:Filter ℕ), (0:ℝ)≤(∫ x in U,q n x ∂A.volume) :=
      Eventually.of_forall fun n=>integral_nonneg_of_ae ((ae_restrict_mem Uo.measurableSet).mono (nn n))
    have above : ∀ᶠ n in (atTop:Filter ℕ), (∫ x in U,q n x ∂A.volume)≤upper n :=
      Eventually.of_forall fun n=>by
        change (∫ x in U,q n x ∂A.volume)≤(∫ x in U,(150:ℝ)*P n x ∂A.volume)
        apply integral_mono_ae (qI n) ((Pol n).const_mul 150)
        exact (ae_restrict_mem Uo.measurableSet).mono fun x hx=>
          show q n x≤150*P n x from (qeq n ⟨x,hx⟩).trans_le (price n ⟨x,hx⟩)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upperLim below above
  have comp : IsCompact K := actual_registered_closed_log_annulus_compact A p C.s₀ (fun y hy=>(tail y hy).1)
  have bound : K⊆U := by
    rintro x ⟨⟨a,t⟩,ha,rfl⟩
    rw [←Cmap]
    exact C.stays a t ha.2.1
  refine ⟨comp,bound,?_⟩
  have Ec (j : Ix3) : ContinuousOn (fun y=>V p y j) (A.halfWrittenTarget U p) :=
    actual_original_native_EPlus_has_continuous_slots_on_the_one_chosen_open_half A I₀ identity
      (fun _=>rfl) U Uo E Z p j (sy p) (po p)
  exact C.actual_same_dimensional_original_H_keeps_a_positive_original_core_mass_for_its_scaled_growing_test
    p i Cmap Uo.measurableSet K comp.measurableSet comp.closure
    (fun a t h=>Cmap ▸ actual_registered_log_shell_reads_inside_its_closed_annulus A p C.s₀ a t h)
    F ψ₀ ψ Ψ inverse Λ tag same seed Λlim K₀ Ed Eprice tail Ec (sy p) (po p) Kᵣ kp slots electric q nn qI qL
    (fun n y hy=>(obs n).2 p y hy)

#print axioms ActualSpinEndHeightCover.actual_the_original_ADM_polar_shell_anchors_the_same_growing_double_sections_from_the_one_original_folded_transport_price
end
end EMClassification.Tod3.SpinEnd
