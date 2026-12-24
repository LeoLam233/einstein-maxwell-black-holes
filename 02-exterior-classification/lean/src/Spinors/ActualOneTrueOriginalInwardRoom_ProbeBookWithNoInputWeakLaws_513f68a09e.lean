import integration_tod3.SpinActualTheOneCanonicalMaxwellBookAndItsFixedInwardRoomsProduceBothGlobalWeakLawsWithNoInputCurrents
import integration_tod3.SpinActualTheNativeWeakLawsAndTheSameTrueGaussSlotsBuildTheCompleteCompactDoubleDiracProbeBook

/-! The original-half laws are now generated batchwise from one
physical compact-crossing family for *the very same* annihilator
test and cutoff regularizer. Then the one original Gauss book uses
them to price all compact transport and spin-connection tests. The
weak laws, their intrinsic divergence and the second observer are
not independently chosen matter fields. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic SpinClifford SpinWeak SwitchedFlux
open scoped Topology ContDiff BigOperators Matrix Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 21100000

variable {M I J Ω : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I] [Fintype J]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [IsManifold CutModel ∞ M] [T2Space M] [LocallyCompactSpace M] [NormalSpace M] [SigmaCompactSpace M]
  [TopologicalSpace Ω] [CompactSpace Ω] {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_same_original_inward_rooms_and_Gauss_measure_supply_the_complete_true_compact_annihilator_probe_book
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
    (t s : M→ℝ) {E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo)}
    (G : ActualUnreflectedPhysicalPairedGeometry (t ∘ Subtype.val) (R ∘ Subtype.val) E Z)
    (G₁ : ActualHorizontalPairedFirstGeometry G) (faceE faceZ : M→SpaceModel)
    (symC : ∀ p y,y∈((A.restrictOpen U Uo).chart p).target→
      ((A.restrictOpen U Uo).metric p y).transpose=(A.restrictOpen U Uo).metric p y)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (trC : ∀ p q x,x∈((A.restrictOpen U Uo).chart p).source∩((A.restrictOpen U Uo).chart q).source→
      ContDiffAt ℝ 2 ((A.restrictOpen U Uo).transition p q) ((A.restrictOpen U Uo).chart p x))
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (sc : Continuous s) (ss : restActualSpatialWrittenSmooth A s) (side : U={x|0<s x})
    (ι : Ω×ℝ→M) (cover : ∀ x∈U,s x≤2→∃ y : Ω,ι (y,s x)=x)
    (fixed : ∀ y,ρ (ι (y,0))=ι (y,0)) (clock : ∀ y,t (ι (y,0))=0)
    (p : J→M) (rooms : ∀ i,ActualFixedOriginalPhysicalInwardRoom A U Uo t E Z (p i))
    (covered : ∀ x∈U,s x≤2→∃ i,x∈(rooms i).band)
    (ξ : ∀ x,F.PhysicalFiber x) (ξs : F.SmoothSection ξ)
    (Ψ : ∀ n,F.SmoothSection (F.actualSquaredCutoffTest (D.markedCutoff n) ξ)) :
    let eu := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo E faceE
    let zu := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo Z faceZ
    let τ := D.markedRegularizer
    let ψ := fun n=>F.actualSquaredCutoffTest (D.markedCutoff n) ξ
    let f := fun n=>F.markedPhysicalSpinRegularizer (τ n) (ψ n)
    let τs : ∀ n,ActualC30RMarkedSpinLift.SmoothRealScalar A (τ n) :=
      fun n p=>contDiffOn_const.mul ((D.markedWeight_written_smooth inverse) p)
    let fs : ∀ n,restActualSpatialWrittenSmooth A (f n) := fun n=>
      (F.actual_marked_positive_regularizer_written_smooth (τ n) (ψ n) (τs n) (D.actual_markedRegularizer_positive n) (Ψ n)).1
    let A₀ := fun n y=>(f n (ι y))^2
    let B₀ := fun n y=>(f n (ρ (ι y)))^2
    let H₀ := t ∘ ι
    let e₀ := actualDoubleSwitchedPairing (A:=A) eu s ∘ ι
    let z₀ := actualDoubleSwitchedPairing (A:=A) zu s ∘ ι
    let η := fun k : Bool=>if k then ρ else Homeomorph.refl M
    let W := fun k=>η k ⁻¹' U
    let w := fun k n (x : U)=>f n (η k x.val)
    let r := fun k n=>actualOriginalHalfScalarZeroExtension (W k)
      (fun x=>actualPhysicalTransportSquare (w k n) E Z ⟨η k x.val,x.property⟩)
    let J₀ := D.actualCompactSourceSpinCurrent F ξ Ψ inverse sm sy
    let source := fun n=>ActualC30RFullCutoff.source F (D.markedCutoff n) (τ n) R ξ
    (∀ i,∃ K : ℝ,0≤K ∧ ∀ᶠ x in D.markedEndFilter i,x∈U→
      |actualDoubleSwitchedPairing (A:=A) eu D.height x|≤K ∧ |actualDoubleSwitchedPairing (A:=A) zu D.height x|≤K) →
    (∀ y,z₀ (y,0)=0) →
    (∀ n,ContinuousOn (f n) U ∧ ContinuousOn (f n ∘ ρ) U ∧ ContinuousOn t U ∧
      ContinuousOn (actualDoubleSwitchedPairing (A:=A) eu s) U ∧ ContinuousOn (actualDoubleSwitchedPairing (A:=A) zu s) U) →
    (∀ n a,a∈({A₀ n,B₀ n,H₀,e₀,z₀}:Set (Ω×ℝ→ℝ))→ContinuousOn a ((univ:Set Ω)×ˢIcc (0:ℝ) 2)) →
    (∀ n,ActualInwardLocalNormalSlopeBound 2 (fun y=>A₀ n y-B₀ n y)) →
    ActualInwardLocalNormalSlopeBound 2 H₀ → ActualInwardLocalNormalSlopeBound 2 z₀ →
    ∃ Bk : ActualOriginalHalfFoldedLedger D U ρ J₀ source,
      (∀ k n,AEStronglyMeasurable (r k n) (A.volume.restrict (W k))) ∧
      (∀ k n x,x∈U→let y:=actualDoubleOrderedObserve ρ k x; 0≤r k n y ∧ r k n y≤150*Bk.folded k n x) ∧
      ∀ k n p y,y∈A.halfWrittenTarget (W k) p→
        r k n ((A.chart p).symm y)=sq3 ((2:ℝ) • actualNativeFrameD (A.metric p)
          (f n ∘ (A.chart p).symm) y-f n ((A.chart p).symm y) • actualOriginalNativeTransportEPlusOnTheChosenHalf A (η k) U Uo E Z p y) := by
  intro eu zu τ ψ f τs fs A₀ B₀ H₀ e₀ z₀ η W w r J₀ source rims conorm openRows traceRows diff lapse shift
  have sym (p : M) (y : SpaceModel) (hy : y∈(A.chart p).target) : (A.metric p y).transpose=A.metric p y :=
    Matrix.ext (fun i j=>sy p y hy j i)
  have fg (n : ℕ) : restActualSpatialWrittenSmooth A (f n ∘ ρ) :=
    H.actual_same_scalar_written_smoothness_after_the_genuine_isometry _ (fs n)
  let ts := G₁.actual_the_same_original_lapse_and_potential_make_the_threshold_smooth
  have law (n : ℕ) := actual_spin_the_same_physical_Maxwell_density_and_fixed_real_inward_cover_pay_both_weak_test_laws_on_the_whole_original_half
    F compatible U Uo s sc ss side ρ (f n) t (fs n) (fg n) ts E Z faceE faceZ sym symC tr trC ι cover fixed clock p rooms covered
    conorm (openRows n) (traceRows n) (diff n) lapse shift
  let d : Bool→ℕ→M→ℝ := fun k n=>Classical.choose (law n) k
  have raw (n : ℕ) := Classical.choose_spec (law n)
  exact D.actual_two_original_weak_laws_and_the_exact_Gauss_source_make_the_complete_measured_book_of_every_real_compact_annihilator_probe
    F inverse sm sy po U Uo ρ H inv sep even mark R sign marked Rm Ri t G G₁ eu zu rims symC trC compatible ξ ξs Ψ d
    (fun k n x hx=>(raw n).2.1 k x hx) (fun k n=>(raw n).2.2.2 k) (fun k n x=>by
      cases k
      · exact (raw n).2.2.1 false x
      · exact (raw n).2.2.1 true x)

#print axioms ActualSpinEndHeightCover.actual_same_original_inward_rooms_and_Gauss_measure_supply_the_complete_true_compact_annihilator_probe_book
end
end EMClassification.Tod3.SpinEnd
