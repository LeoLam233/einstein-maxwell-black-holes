import integration_tod3.SpinActualTheOnePhysicalGrowingSeedAndOriginalHalfBuildTheWholeDoubledSequenceAndItsUnreflectedPriceR2
import integration_tod3.SpinActualOneTrueOriginalGaussHalfAndItsRealInwardRoomsGiveTheWholeDoubledWeightedDiracDensity

/-! The compact annihilator and the growing correction theorem use the
same physical double, original Maxwell/Gauss data and inward rooms:
the density of the weighted Dirac range is a consequence of the true
compact tests, not a hypothesis of the growing approximation. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic SpinClifford SpinWeak SwitchedFlux SpatialChartCovariance
  SpinRegularization
open scoped Topology ContDiff Matrix Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 25000000

variable {M I Ω : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [IsManifold CutModel ∞ M] [T2Space M] [LocallyCompactSpace M] [NormalSpace M] [SigmaCompactSpace M]
  [TopologicalSpace Ω] [CompactSpace Ω] {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_one_c30r_physical_double_pays_its_own_weighted_density_and_the_whole_original_growing_Dirac_correction_budget
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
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
    (rays : ActualMarkedOneSidedRays (A:=A) D U
      (actualOriginalNativeTransportEPlusOnTheChosenHalf A (Homeomorph.refl M) U Uo E Z) Y μ)
    (ψ₀ : ∀ x,F.PhysicalFiber x) (S₀ : F.SmoothSection ψ₀) (supp : F.sectionSupport ψ₀⊆U)
    (seed : MemLp (B.readHilbert F (F.physicalDirac ψ₀)) 2
      (SpinWeightedMeasure A.volume (fun x=>(D.markedWeight x)⁻¹)))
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
    (rim : ∀ n i,(∀ᶠ x in D.markedEndFilter i,x∈U)→Tendsto
      (actualOneNativeDiagonalGrowingRim F (actualOriginalGrowingTau D n) t D.height
        (actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo E (fun _=>0))
        (actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo Z (fun _=>0))
        (actual_spin_the_original_growing_weight_is_smooth_in_the_same_physical_metric_coordinates D inverse n)
        (actual_spin_the_original_growing_weight_on_the_same_end_is_everywhere_positive D n) sm sym ψ₀ S₀)
      (D.markedEndFilter i) (𝓝 0)) :
    let R : M→ℝ := actualSpatialAtlasScalarCurvature A
    let τ : ℕ→M→ℝ := actualOriginalGrowingTau D
    let τs : ∀ n,ActualC30RMarkedSpinLift.SmoothRealScalar A (τ n) :=
      actual_spin_the_original_growing_weight_is_smooth_in_the_same_physical_metric_coordinates D inverse
    let τp : ∀ (n : ℕ) (x : M),0<τ n x := actual_spin_the_original_growing_weight_on_the_same_end_is_everywhere_positive D
    let corrected (η : ℕ→(∀ x : M,F.PhysicalFiber x)) (n : ℕ) : ∀ x : M,F.PhysicalFiber x := F.sectionAdd ψ₀ (η n)
    let reg (η : ℕ→(∀ x : M,F.PhysicalFiber x)) (n : ℕ) : M→ℝ := F.markedPhysicalSpinRegularizer (τ n) (corrected η n)
    let energy (η : ℕ→(∀ x : M,F.PhysicalFiber x)) (Ψ : ∀ n : ℕ,F.SmoothSection (corrected η n)) (n : ℕ) : RestActualSpatialDivergenceField A :=
      F.markedSpinEnergyDivergenceField (τ n) (corrected η n) (τs n) (τp n) (Ψ n) sm sym
    let spinSource (η : ℕ→(∀ x : M,F.PhysicalFiber x)) (n : ℕ) : M→ℝ :=
      F.markedSameSpinBookSource (τ n) R (corrected η n)
    ∃ (η : ℕ→(∀ x : M,F.PhysicalFiber x)) (Ψ : ∀ n,F.SmoothSection (corrected η n))
      (W : ActualSingleHalfGrowingLedger D U ρ (energy η Ψ) (spinSource η)),
      (∀ n,F.SmoothSection (η n) ∧ IsCompact (F.sectionSupport (η n))) ∧
      (∀ n i,∀ᶠ x in D.markedEndFilter i,corrected η n x=ψ₀ x ∧
        F.physicalDirac (corrected η n) x=F.physicalDirac ψ₀ x) ∧
      (∀ n,Measurable (W.folded n) ∧ IntegrableOn (W.folded n) U A.volume) ∧
      Tendsto (fun n=>∫ x in U,W.folded n x ∂A.volume) atTop (𝓝 0) ∧
      ∀ n (x : U),
        0≤W.folded n x.val ∧
        F.markedSameSpinBookCost (τ n) R (corrected η n) (energy η Ψ n) x.val≤W.folded n x.val ∧
        actualPhysicalTransportSquare (reg η n ∘ Subtype.val) E Z x≤150*W.folded n x.val ∧
        ((reg η n x.val)^2+(reg η n (ρ x.val))^2)*defectQuadratic (G.S x)≤
          (195*commonDefectWeight (G.S x))*W.folded n x.val := by
   classical
   have cutoff (n : ℕ) (x : M) (hx : x∈U) : D.markedCutoff n (ρ x)=D.markedCutoff n x :=
     congrArg (actualSpinSmoothTailCutoff (actualC30RSpinCutoffScale n)) (height x)
   have mk (p : M) : F.coframe p=ᶠ[𝓝 (A.chart p p)] fun y=>actualPhysicalOrientedSpinCoframe (mark p) (A.metric p y) :=
     ((A.chart p).open_target.eventually_mem ((A.chart p).map_source (A.memSource p))).mono
       (fun y hy=>marked p y hy)
   have dense := D.actual_one_genuine_original_gauss_half_has_dense_true_doubled_Dirac_range
     μ F B inverse sm sym pos U Uo ρ H inv height cutoff mark sign marked
       t s G G₁ compatible sc ss side ι cover fixed anti original null R₀ R₀p Rb b V
       native endVol rays ic clock seeds zero jet bounds
   exact D.actual_one_growing_seed_and_the_same_ordinary_maxwell_half_produce_the_genuine_weighted_corrections_and_their_entire_unreflected_price
     F B inverse sm sym pos U Uo ρ H inv (fun x _=>height x) mark sign mk t s G G₁
       compatible sc ss side anti original null ι cover fixed R₀ R₀p Rb b V native endVol ends bounds
       dense ψ₀ S₀ supp seed ic clock seeds zero jet rim

#print axioms ActualSpinEndHeightCover.actual_one_c30r_physical_double_pays_its_own_weighted_density_and_the_whole_original_growing_Dirac_correction_budget
end
end EMClassification.Tod3.SpinEnd
