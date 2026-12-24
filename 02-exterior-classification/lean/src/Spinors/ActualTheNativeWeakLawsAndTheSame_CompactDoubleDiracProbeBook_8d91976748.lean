import integration_tod3.SpinActualOneCanonicalOriginalMaxwellBookPaysBothPhysicalOrdersOfTheFoldedDiracDensity
import integration_tod3.SpinActualTheObservedTransportSquareOnEitherHalfIsTheSameMeasurableOriginalSpinAmplitudeDefect
import integration_tod3.SpinActualTheSameNativeAnnihilatorCutoffAutomaticallyHasBothTrueMarkedHalfRimLimits
import integration_tod3.SpinActualTheTrueWeakOriginalSideSwitchedLawProvidesEverySeparateCompactGradientPairingWithoutAnExtraIntegrabilityPremise

/-! The exact probe family for the weighted annihilator gets a
complete measured folded book from two weak laws, the same actual
Gauss slots and the end bounds. The residual observed on the
second side is the transported physical residual of that original
book. No auxiliary scalar dissipation or rim is prescribed. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic SpinClifford SpinWeak SwitchedFlux
open scoped Topology ContDiff BigOperators Matrix Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 15000000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [IsManifold CutModel ∞ M] [T2Space M] [LocallyCompactSpace M] [NormalSpace M] [SigmaCompactSpace M]
  {A : ActualSpatialMetricAtlas M}

theorem actual_spin_each_order_of_one_genuine_smooth_scalar_is_written_smooth_in_the_real_original_open_atlas
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (ρ : M≃ₜ M) (H : ActualNativeSpatialIsometry A ρ)
    (f : M→ℝ) (fs : restActualSpatialWrittenSmooth A f) (k : Bool) :
    restActualSpatialWrittenSmooth (A.restrictOpen U Uo) (fun x : U=>f ((if k then ρ else Homeomorph.refl M) x.val)) := by
  cases k
  · exact A.actual_written_scalar_remains_smooth_in_the_true_open_restricted_atlas U Uo f fs
  · exact A.actual_written_scalar_remains_smooth_in_the_true_open_restricted_atlas U Uo (f ∘ ρ)
      (H.actual_same_scalar_written_smoothness_after_the_genuine_isometry f fs)

theorem ActualSpinEndHeightCover.actual_two_original_weak_laws_and_the_exact_Gauss_source_make_the_complete_measured_book_of_every_real_compact_annihilator_probe
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sy : ∀ p y,y∈(A.chart p).target→∀ i j,A.metric p y i j=A.metric p y j i)
    (po : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (ρ : M≃ₜ M) (H : ActualNativeSpatialIsometry A ρ)
    (inv : ∀ x,ρ (ρ x)=x) (sep : ∀ x∈U,ρ x∉U) (even : ∀ x∈U,D.height (ρ x)=D.height x)
    (mark R : M→ℝ) (sign : ∀ x,mark x=1 ∨ mark x= -1)
    (marked : ∀ x,F.coframe x=ᶠ[𝓝 (A.chart x x)](fun y=>actualPhysicalOrientedSpinCoframe (mark x) (A.metric x y)))
    (Rm : ∀ x,R x=actualNativeFullScalarCurvature (A.metric x) (A.chart x x)) (Ri : ∀ x,R (ρ x)=R x)
    (t : M→ℝ) {E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo)}
    (G : ActualUnreflectedPhysicalPairedGeometry (t ∘ Subtype.val) (R ∘ Subtype.val) E Z)
    (G₁ : ActualHorizontalPairedFirstGeometry G) (e z : M→SpaceModel)
    (bounded : ∀ i,∃ K : ℝ,0≤K ∧ ∀ᶠ x in D.markedEndFilter i,x∈U→
      |actualDoubleSwitchedPairing (A:=A) e D.height x|≤K ∧ |actualDoubleSwitchedPairing (A:=A) z D.height x|≤K)
    (symC : ∀ p y,y∈((A.restrictOpen U Uo).chart p).target→
      ((A.restrictOpen U Uo).metric p y).transpose=(A.restrictOpen U Uo).metric p y)
    (trC : ∀ p q x,x∈((A.restrictOpen U Uo).chart p).source∩((A.restrictOpen U Uo).chart q).source→
      ContDiffAt ℝ 2 ((A.restrictOpen U Uo).transition p q) ((A.restrictOpen U Uo).chart p x))
    (compatible : ∀ φ:M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (ξ : ∀ x,F.PhysicalFiber x) (ξs : F.SmoothSection ξ)
    (Ψ : ∀ n,F.SmoothSection (F.actualSquaredCutoffTest (D.markedCutoff n) ξ))
    (d : Bool→ℕ→M→ℝ) (off : ∀ k n x,x∉U→d k n x=0) :
    let C := A.restrictOpen U Uo
    let τ := D.markedRegularizer
    let ψ := fun n=>F.actualSquaredCutoffTest (D.markedCutoff n) ξ
    let f := fun n=>F.markedPhysicalSpinRegularizer (τ n) (ψ n)
    let τs : ∀ n,ActualC30RMarkedSpinLift.SmoothRealScalar A (τ n) :=
      fun n p=>contDiffOn_const.mul ((D.markedWeight_written_smooth inverse) p)
    let fs : ∀ n,restActualSpatialWrittenSmooth A (f n) := fun n=>
      (F.actual_marked_positive_regularizer_written_smooth (τ n) (ψ n) (τs n) (D.actual_markedRegularizer_positive n) (Ψ n)).1
    let η := fun k : Bool=>if k then ρ else Homeomorph.refl M
    let W := fun k=>η k ⁻¹' U
    let w := fun k n (x : U)=>f n (η k x.val)
    let ws : ∀ k n,restActualSpatialWrittenSmooth C (w k n) := fun k n=>
      actual_spin_each_order_of_one_genuine_smooth_scalar_is_written_smooth_in_the_real_original_open_atlas U Uo ρ H (f n) (fs n) k
    let r := fun k n=>actualOriginalHalfScalarZeroExtension (W k)
      (fun x=>actualPhysicalTransportSquare (w k n) E Z ⟨η k x.val,x.property⟩)
    let J := D.actualCompactSourceSpinCurrent F ξ Ψ inverse sm sy
    let source := fun n=>ActualC30RFullCutoff.source F (D.markedCutoff n) (τ n) R ξ
    let j := fun k n=>actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ k (f n) t e z
    (∀ k n,ActualPhysicalCompactSwitchStokes (A:=A) (d k n) (j k n)) →
    (∀ (k : Bool) (n : ℕ) (x : U),d k n x.val=
      (actualPairedWrittenPhysicalSwitch (w k n) (w (!k) n) (t ∘ Subtype.val) (ws k n) (ws (!k) n)
        G₁.actual_the_same_original_lapse_and_potential_make_the_threshold_smooth E Z symC trC).readIntrinsic x) →
    ∃ Bk : ActualOriginalHalfFoldedLedger D U ρ J source,
      (∀ k n,AEStronglyMeasurable (r k n) (A.volume.restrict (W k))) ∧
      (∀ k n x,x∈U → let y := actualDoubleOrderedObserve ρ k x; 0≤r k n y ∧ r k n y≤150*Bk.folded k n x) ∧
      ∀ k n p y,y∈A.halfWrittenTarget (W k) p→
        r k n ((A.chart p).symm y)=sq3 ((2:ℝ) • actualNativeFrameD (A.metric p)
          (f n ∘ (A.chart p).symm) y-f n ((A.chart p).symm y) • actualOriginalNativeTransportEPlusOnTheChosenHalf A (η k) U Uo E Z p y) := by
  intro C τ ψ f τs fs η W w ws r J source j laws read
  have sym (p : M) (y : SpaceModel) (hy : y∈(A.chart p).target) : (A.metric p y).transpose=A.metric p y :=
    Matrix.ext (fun i j=>sy p y hy j i)
  have tR (x : M) (hx : x∈U) : 0≤t x ∧ t x≤1 := by
    have Q := G.actual_true_threshold_bound_from_its_existing_original_lapse_price ⟨x,hx⟩
    exact ⟨Q.1,Q.2.trans (by norm_num)⟩
  have rims := D.actual_the_one_compact_annihilator_family_pays_both_original_side_current_rims_on_every_true_end
    F inverse sm sy U ρ even t tR e z bounded ξ ξs Ψ
  have pay (k : Bool) (n : ℕ) (x : U) :=
    actual_spin_one_true_original_Gauss_Maxwell_book_gives_pointwise_positive_folded_density_and_both_observed_transport_prices
      F (τ n) R (ψ n) (τs n) (D.actual_markedRegularizer_positive n) (Ψ n) sm sym po ρ H inv U Uo sep
      mark sign marked Rm Ri G G₁ G₁.actual_the_same_original_lapse_and_potential_make_the_threshold_smooth
      symC trC (fun k=>d k n) (fun k=>off k n) (fun k=>ws k n) (fun k=>read k n) k x
  let Bk := D.actual_original_half_folded_book_assembled_from_the_native_weak_laws_true_limits_and_pointwise_physical_price
    U ρ J source d j laws compatible rims (fun k n x hx=>(pay k n ⟨x,hx⟩).1)
  have Hi (k : Bool) : ActualNativeSpatialIsometry A (η k) := by
    cases k
    · exact actual_identity_spatial_isometry_from_its_own_smooth_metric_transitions A sm
    · exact H
  have hInv (k : Bool) (x : M) : η k (η k x)=x := by
    cases k
    · rfl
    · exact inv x
  have observed (k : Bool) (n : ℕ) := actual_same_original_transport_square_on_the_chosen_open_half_reads_the_native_observed_spin_amplitude
    A (η k) (Hi k) (hInv k) U Uo E Z sy po (f n) (fs n)
  refine ⟨Bk,fun k n=>(observed k n).1.aestronglyMeasurable,?_,fun k n=>(observed k n).2⟩
  intro k n x hx
  exact (pay k n ⟨x,hx⟩).2.2.2.1

#print axioms actual_spin_each_order_of_one_genuine_smooth_scalar_is_written_smooth_in_the_real_original_open_atlas
#print axioms ActualSpinEndHeightCover.actual_two_original_weak_laws_and_the_exact_Gauss_source_make_the_complete_measured_book_of_every_real_compact_annihilator_probe
end
end EMClassification.Tod3.SpinEnd
