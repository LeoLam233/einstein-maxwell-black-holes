import integration_tod3.SpinActualTheOneOriginalADMTailProducesBothTrueRayUsesOnTheSamePositiveDoubleWithoutAnyCopiedElectricField
import integration_tod3.SpinActualTheOriginalADMGrowingTestInItsUnchangedSpinChartSuppliesThePhysicalSourceAndEveryOriginalDiagonalRim
import integration_tod3.SpinActualTheSamePhysicalDoubleAndItsOneOriginalGaussBookConstructTheGrowingCorrectionsWithoutPrescribingWeightedDensity
import integration_tod3.SpinActualTheOneOriginalADMAnchorAndItsMeasuredFoldedBudgetEraseTheSamePhysicalGaussDefect

/-!
A single actual doubled spin metric and its existing original half
supply all of the spinor existence and normalization used in the
physical rigidity step. This entry only reads the original
electromagnetic and Gauss fields. Its geometric inputs are the
true fixed inward rooms and the same original ADM asymptotics,
not weak test laws, a growing spinor, a density theorem, or an
assumed nonzero compact-core spinor amplitude.
-/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic SpinClifford SpinWeak
  SwitchedFlux SpinRegularization SpinCompactness Recovery SpatialChartCovariance
open scoped Topology ContDiff Matrix Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

variable {M I Ω : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [IsManifold CutModel ∞ M] [T2Space M] [LocallyCompactSpace M] [NormalSpace M] [SigmaCompactSpace M]
  [TopologicalSpace Ω] [CompactSpace Ω] {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_one_unmodified_ADM_tail_and_its_own_inward_double_produce_zero_original_Gauss_defect_and_the_improved_spinors_without_prescribing_a_seed_density_or_anchor
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (B : ActualSpinBorelPartition A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (ρ : M≃ₜ M) (H : ActualNativeSpatialIsometry A ρ)
    (inv : ∀ x,ρ (ρ x)=x) (height : ∀ x,D.height (ρ x)=D.height x)
    (mark : M→ℝ) (sign : ∀ x,mark x=1 ∨ mark x= -1)
    (marked : ∀ p y,y∈(A.chart p).target→F.coframe p y=actualPhysicalOrientedSpinCoframe (mark p) (A.metric p y))
    (t s : M→ℝ) {E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo)}
    (G : ActualUnreflectedPhysicalPairedGeometry (t ∘ Subtype.val)
      (actualSpatialAtlasScalarCurvature A ∘ Subtype.val) E Z) (G₁ : ActualHorizontalPairedFirstGeometry G)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (sc : Continuous s) (ss : restActualSpatialWrittenSmooth A s) (side : U={x|0<s x})
    (anti : ∀ x,s (ρ x)= -s x) (original : IsPreconnected U) (null : A.volume {x : M | s x=0}=0)
    (ι : Ω×ℝ→M) (cover : ∀ x∈U,s x≤2→∃ y : Ω,ι (y,s x)=x)
    (fixed : ∀ y,ρ (ι (y,0))=ι (y,0))
    (R₀ : ℝ) (R₀p : 0≤R₀) (Rb : ∀ x,|actualSpatialAtlasScalarCurvature A x|≤R₀)
    (b V : ℝ)
    (native : ∀ i x,x∈D.tail i→2<D.depth i x→
      ∃ p,∃ _ : x∈(A.chart p).source,
        let d := F.nativeScalarGradient p (D.depth i ∘ (A.chart p).symm) (A.chart p x)
        SpinClifford.dot d d≤b^2)
    (endVol : ∀ (i : I) (k : ℕ),A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}≤ENNReal.ofReal V)
    (ends : ∀ i,(∀ᶠ x in D.markedEndFilter i,x∈U) ∨ (∀ᶠ x in D.markedEndFilter i,x∉U))
    (bounds : ∀ i,∃ c : ℝ,0≤c ∧ ∀ᶠ x in D.markedEndFilter i,∀ h : x∈U,
      |E.pairing (D.height ∘ Subtype.val) ⟨x,h⟩|≤c ∧
      |Z.pairing (D.height ∘ Subtype.val) ⟨x,h⟩|≤c)
    (ic : ContinuousOn ι ((univ : Set Ω) ×ˢ Icc (0:ℝ) 2))
    (clock : ∀ a r,r∈Icc (0:ℝ) 2→s (ι (a,r))=r)
    (seeds : ∀ p : (ι '' ((univ : Set Ω) ×ˢ Icc (0:ℝ) 2)),ActualFixedOriginalPhysicalInwardRoomSeed A U Uo t E Z p.val)
    (zero : ∀ p : (ι '' ((univ : Set Ω) ×ˢ Icc (0:ℝ) 2)),p.val∉U→t p.val=0 ∧
      (seeds p).t₀ (A.chart p.val p.val)=t p.val ∧
      (fderiv ℝ (s ∘ (A.chart p.val).symm) (A.chart p.val p.val))
        (WithLp.toLp 2 ((seeds p).Z₀ (A.chart p.val p.val)))=0)
    (jet : ∀ q∈((univ : Set Ω) ×ˢ Icc (0:ℝ) 2),let p:=ι q
      ∃ (O : Set (Ω×ℝ)) (k : Ω×ℝ→SpaceModel),IsOpen O ∧ q∈O ∧
        ContinuousOn (A.chart p ∘ ι) O ∧ ContinuousOn k O ∧
        ∀ z∈O,z.2∈Ioo (0:ℝ) 2→ι z∈(A.chart p).source ∧
          HasDerivAt (fun r=>A.chart p (ι (z.1,r))) (k z) z.2)
    (p : M) (i : I) (hp : D.tail i⊆(A.chart p).source) (iU : D.tail i⊆U)
    (Λ : M→ℝ) (Ls : ContDiffOn ℝ ∞ (Λ ∘ (A.chart p).symm) (A.chart p).target)
    (Lp : ∀y∈(A.chart p).target,0<Λ ((A.chart p).symm y))
    (μ : ℝ) (mp : 0<μ) (Rc k C K : ℝ) (kp : 0<k) (C₀ : 0≤C) (K₀ : 0≤K)
    (rad : ∀ᶠx in D.markedEndFilter i,‖A.chart p x‖=Real.exp (D.height x))
    (outer : ∀y : SpaceModel,Rc≤‖y‖→y∈(A.chart p).target ∧
      (A.chart p).symm y∈D.tail i ∧ D.depth i ((A.chart p).symm y)=Real.log ‖y‖)
    (lc : ∀ y : ℝ→SpaceModel,(∀ᶠr in atTop,‖y r‖=r)→
      Tendsto (fun r=>Λ ((A.chart p).symm (y r))/r) atTop (𝓝 μ⁻¹))
    (metric : Tendsto (fun x a b=>nativeSpinConformalMetric (A.metric p)
      (Λ ∘ (A.chart p).symm) (A.chart p x) a b) (D.markedEndFilter i) (𝓝 actualSpinIdentitySlots))
    (optjet : ∀ᶠx in D.markedEndFilter i,(Λ x)^2*actualNativeMetricAxisJetCost
      (nativeSpinConformalMetric (A.metric p) (Λ ∘ (A.chart p).symm)) (A.chart p x)
      ≤C*Real.exp (-k*D.height x))
    (sidePrice : ∀ᶠx in D.markedEndFilter i,t x≤4/5)
    (price : ∀y : SpaceModel,Rc≤‖y‖→
      |actualNativeElectricCoefficient (A.metric p)
        (actualOriginalNativeTransportEPlusOnTheChosenHalf A (Homeomorph.refl M) U Uo E Z p) y y/2-1|
        ≤K*((1+Real.log ‖y‖)/‖y‖))
    (Hᵣ Bᵣ : ℝ) (Bᵣ₀ : 0≤Bᵣ)
    (wc : Continuous (fun x=>commonDefectWeight (G.S x)))
    (dc : Continuous (fun x=>defectQuadratic (G.S x)))
    (np : ∀x,0<(G.S x).n) (endSequence : ℕ→U)
    (endN : Tendsto (fun n=>(G.S (endSequence n)).n) atTop (𝓝 0))
    (pFar : ∃x,0<(G.S x).p) :
    let E₀ := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo E (fun _=>0)
    let Z₀ := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo Z (fun _=>0)
    let d := fun x=>actualNativeFrameD (A.metric p) (D.height ∘ (A.chart p).symm) (A.chart p x)
    let a := fun x=>dot (d x) (actualNativeFrameD (A.metric p) (Λ ∘ (A.chart p).symm) (A.chart p x))
    (∀ᶠx in D.markedEndFilter i,|a x/Λ x|≤Hᵣ ∧ dot (d x) (d x)≤Bᵣ^2) →
    Tendsto (fun x=>Λ x*(actualDoubleSwitchedPairing (A:=A) E₀ D.height x -
      actualDoubleSwitchedPairing (A:=A) Z₀ D.height x/2)-a x) (D.markedEndFilter i) (𝓝 0) →
    let Cplus := A.restrictOpen U Uo
    let Fplus := F.restrictOpenPhysical U Uo
    let u := fun x=>Real.log ((G.S x).p+(G.S x).n)
    ∃ (W : ActualOneOriginalGrowingDiracSequence Fplus),
      W.τ=(fun n=>actualOriginalGrowingTau D n ∘ Subtype.val) ∧
      (∀x,defectQuadratic (G.S x)=0) ∧
      (∀x,G₁.K x=0 ∧ E.divergence x=0) ∧
      ∀x,Nonempty (ActualLocalImprovedLimitAtPoint Cplus u x) := by
  classical
  intro E₀ Z₀ d a radialBound radialErr Cplus Fplus u
  have tR (x : M) (hx : x∈U) : 0≤t x ∧ t x≤1 := by
    have h := G.actual_true_threshold_bound_from_its_existing_original_lapse_price ⟨x,hx⟩
    exact ⟨h.1,h.2.trans (by norm_num)⟩
  have sy (y : SpaceModel) (hy : y∈(A.chart p).target) (j l : Ix3) :
      A.metric p y j l=A.metric p y l j :=
    congrFun (congrFun (sym p y hy) l) j
  have markA (q : M) (y : SpaceModel) (hy : y∈(A.chart q).target) :
      F.coframe q=ᶠ[𝓝 y](fun z=>actualPhysicalOrientedSpinCoframe (mark q) (A.metric q z)) :=
    ((A.chart q).open_target.eventually_mem hy).mono (fun z hz=>marked q z hz)
  have seedData := D.actual_one_true_ADM_conformal_jet_and_its_original_Maxwell_error_produce_the_mass_calibrated_growing_seed_its_weighted_source_and_every_original_rim
    F B inverse sm sym pos U Uo t E Z tR p i hp iU (mark p) (sign p) (markA p) Λ Ls Lp μ mp Rc k C V
    kp C₀ rad outer lc metric optjet endVol sidePrice bounds Hᵣ Bᵣ Bᵣ₀ radialBound radialErr
  let ψ₀ : ∀x : M,F.PhysicalFiber x := Classical.choose seedData
  have seedSection := Classical.choose_spec seedData
  let S₀ : F.SmoothSection ψ₀ := Classical.choose seedSection
  have seed := Classical.choose_spec seedSection
  have rayData := D.actual_one_original_ADM_radius_and_its_signed_Maxwell_estimate_construct_the_same_true_positive_rays_needed_for_both_Dirac_density_and_its_unscaled_growing_anchor
    sm U Uo E Z p i iU Λ μ mp sy (pos p) Rc K K₀ outer lc metric price
  let rays : ActualMarkedOneSidedRays (A:=A) D U
      (actualOriginalNativeTransportEPlusOnTheChosenHalf A (Homeomorph.refl M) U Uo E Z)
      GraphUnitSphere actualSpinAngularMeasure := Classical.choose rayData
  have ray := Classical.choose_spec rayData
  have folded := D.actual_one_c30r_physical_double_pays_its_own_weighted_density_and_the_whole_original_growing_Dirac_correction_budget
    actualSpinAngularMeasure F B inverse sm sym pos U Uo ρ H inv height mark sign marked t s G G₁ compatible
    sc ss side anti original null ι cover fixed R₀ R₀p Rb b V native endVol ends bounds rays ψ₀ S₀ (seed.1.trans iU)
      seed.2.1 ic clock seeds zero jet seed.2.2.2
  let η : ℕ→(∀x : M,F.PhysicalFiber x) := Classical.choose folded
  have foldedη := Classical.choose_spec folded
  let ψ (n : ℕ) : ∀x : M,F.PhysicalFiber x := F.sectionAdd ψ₀ (η n)
  let Ψ : ∀n,F.SmoothSection (ψ n) := Classical.choose foldedη
  have foldedΨ := Classical.choose_spec foldedη
  let τ := actualOriginalGrowingTau D
  let τs := actual_spin_the_original_growing_weight_is_smooth_in_the_same_physical_metric_coordinates D inverse
  let τp := actual_spin_the_original_growing_weight_on_the_same_end_is_everywhere_positive D
  let J := fun n=>F.markedSpinEnergyDivergenceField (τ n) (ψ n) (τs n) (τp n) (Ψ n) sm sym
  let S := fun n=>F.markedSameSpinBookSource (τ n) (actualSpatialAtlasScalarCurvature A) (ψ n)
  let W : ActualSingleHalfGrowingLedger D U ρ J S := Classical.choose foldedΨ
  have data := Classical.choose_spec foldedΨ
  have aimed := D.actual_one_original_ADM_annulus_and_the_same_unbroken_folded_price_produce_zero_physical_Gauss_defect_and_the_improved_original_spinors
    F inverse sm sym pos U Uo original mark sign markA (t ∘ Subtype.val) E Z G G₁ wc dc rays p i ray.1 ψ₀ ψ Ψ
    (fun x=>μ*Λ x) ray.2.2.2.1 (fun n=>(data.2.1 n i).mono (fun _ h=>h.1))
    seed.2.2.1 ray.2.2.2.2.1 (4*K*Real.exp (-rays.s₀/2)) ray.2.2.2.2.2.2.1 ray.2.2.2.2.2.2.2
    (fun y hy=>(ray.2.2.1 y hy).1) (μ^2+1) (by positivity) (fun y hy=>(ray.2.2.1 y hy).2.2)
    ray.2.2.2.2.2.1 ρ W.folded (fun n=>(data.2.2.1 n).1)
    (fun n x hx=>(data.2.2.2.2 n ⟨x,hx⟩).1) (fun n=>(data.2.2.1 n).2)
    data.2.2.2.1 np endSequence endN pFar (fun n x=>(data.2.2.2.2 n x).2)
  let W₀ : ActualOneOriginalGrowingDiracSequence Fplus := Classical.choose aimed
  have W₀d := Classical.choose_spec aimed
  exact ⟨W₀,W₀d.1,W₀d.2.2.2.1,W₀d.2.2.2.2.1,W₀d.2.2.2.2.2⟩

#print axioms ActualSpinEndHeightCover.actual_one_unmodified_ADM_tail_and_its_own_inward_double_produce_zero_original_Gauss_defect_and_the_improved_spinors_without_prescribing_a_seed_density_or_anchor
end
end EMClassification.Tod3.SpinEnd
