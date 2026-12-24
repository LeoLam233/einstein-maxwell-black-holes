import integration_tod3.SpinActualOnePhysicalInwardBandBuildsTheSameFoldedBookForArbitrarySmoothGrowingAndCompactSpinors
import integration_tod3.SpinActualOneOriginalGrowingSeedRimTransfersToEveryTrueCompactDiracCorrectionOnTheDoubleR2
import integration_tod3.SpinActualTheGrowingDoubleConsumesOnlyTheOriginalOrderRimAndNeverRequiresTheReverseOrderLimit
import integration_tod3.SpinActualGrowingSequenceSameFoldedSource
import integration_tod3.SpinActualEachFixedOriginalGrowingSeedWithItsTrueGeometricRimProducesAllLocalDiracDataWithoutAssumingAnySpinorSequence
import integration_tod3.SpinActualMarkedGrowingSourceBorel
import integration_tod3.SpinActualMarkedRegularizationIntegrable
import integration_tod3.SpinActualTheGenuineNullCompactSeamAndTheSameMetricIsometryProduceTheWholePhysicalDoubleMeasureSplit

/-!
The actual weighted Dirac corrections to one original growing seed pay
the entire growing exhaustion on the physical double in the original
order. Both halves use the same physical volume and spin section, but
only the original half supplies the switched Maxwell density. No weak
Maxwell law, source size, reversed growing rim, or eventual boundary
value of a corrected spinor is assumed.
-/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic SpinClifford SpinWeak SwitchedFlux SpatialChartCovariance
  SpinRegularization
open scoped Topology ContDiff Matrix Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 25000000

variable {M I Ω : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [TopologicalSpace Ω] {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_one_growing_seed_and_the_same_ordinary_maxwell_half_produce_the_genuine_weighted_corrections_and_their_entire_unreflected_price
    [IsManifold CutModel ∞ M] [T2Space M] [LocallyCompactSpace M] [NormalSpace M] [SigmaCompactSpace M]
    [CompactSpace Ω]
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (B : ActualSpinBorelPartition A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (ρ : M≃ₜ M) (H : ActualNativeSpatialIsometry A ρ)
    (inv : ∀ x,ρ (ρ x)=x) (height : ∀ x∈U,D.height (ρ x)=D.height x)
    (mark : M→ℝ) (sign : ∀ x,mark x=1 ∨ mark x= -1)
    (marked : ∀ x,F.coframe x=ᶠ[𝓝 (A.chart x x)](fun y=>actualPhysicalOrientedSpinCoframe (mark x) (A.metric x y)))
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
    (dense : (B.actualWeightedDiracRange F sm D.markedWeight
      D.markedWeight_continuous D.markedWeight_positive).topologicalClosure=⊤)
    (ψ₀ : ∀ x : M,F.PhysicalFiber x) (S₀ : F.SmoothSection ψ₀) (supp : F.sectionSupport ψ₀⊆U)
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
  intro R τ τs τp corrected reg energy spinSource
  let e₀ := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo E (fun _=>0)
  let z₀ := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo Z (fun _=>0)
  run_tac do
    dbg_trace "growing: entered the true local half"
    pure ()
  have sep (x : M) (hx : x∈U) : ρ x∉U := by
    have h : 0<s x := (show x∈{q | 0<s q} from side ▸ hx)
    intro Hx
    have z : 0<s (ρ x) := (show ρ x∈{q | 0<s q} from side ▸ Hx)
    rw [anti] at z
    linarith only [h,z]
  have band :=
    actual_spin_the_same_true_inward_band_pays_the_two_local_physical_orders_for_every_growing_or_compact_regularized_spinor
      F sm sym pos U Uo ρ H inv sep mark sign marked t s G G₁ compatible sc ss side ι cover fixed ic clock seeds zero jet
  let faceE : M→SpaceModel := Classical.choose band
  have bandZ := Classical.choose_spec band
  let faceZ : M→SpaceModel := Classical.choose bandZ
  have book := Classical.choose_spec bandZ
  run_tac do
    dbg_trace "growing: arbitrary spinor band built"
    pure ()
  let e := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo E faceE
  let z := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo Z faceZ
  have Rc : Continuous R := (actual_spatial_atlas_scalar_production A sm sym pos).1
  have ΛI : Integrable (D.markedPhysicalRegularizationDensity F) A.volume :=
    D.actual_marked_physical_regularization_density_integrable F inverse b V native endVol
  have corr := D.actual_growing_corrected_sequence_pays_its_own_folded_book_source
    F B inverse sm dense ψ₀ S₀ seed R Rc R₀ R₀p Rb ΛI
  let η : ℕ→(∀ x : M,F.PhysicalFiber x) := Classical.choose corr
  have data := Classical.choose_spec corr
  have ηs := data.1
  have Ψ : ∀ n,F.SmoothSection (F.sectionAdd ψ₀ (η n)) := data.2.1
  have tails := data.2.2.1
  have srcI := data.2.2.2.1
  have srcSmall := data.2.2.2.2.2
  run_tac do
    dbg_trace "growing: weighted corrections built"
    pure ()
  let ψ := fun n=>F.sectionAdd ψ₀ (η n)
  let f := fun n=>F.markedPhysicalSpinRegularizer (τ n) (ψ n)
  let J := fun n=>F.markedSpinEnergyDivergenceField (τ n) (ψ n) (τs n) (τp n) (Ψ n) sm sym
  let source := fun n=>F.markedSameSpinBookSource (τ n) R (ψ n)
  let j := fun n=>actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ false (f n) t e z
  have dAll (n : ℕ) := book (τ n) (ψ n) (τs n) (τp n) (Ψ n)
  let d : ℕ→M→ℝ := fun n=>Classical.choose (dAll n) false
  have rows (n : ℕ) := Classical.choose_spec (dAll n)
  have dm (n : ℕ) : Measurable (d n) := (rows n).1 false
  have stokes (n : ℕ) : ActualPhysicalCompactSwitchStokes (A:=A) (d n) (j n) := (rows n).2.1 false
  have costs (n : ℕ) (x : U) := (rows n).2.2 false x
  run_tac do
    dbg_trace "growing: original selected source"
    pure ()
  have original' : IsPreconnected {x : M | 0<s x} := side ▸ original
  have measures :=
    actual_spin_the_signed_original_double_and_its_true_isometry_produce_both_open_half_measures_and_the_dense_full_support
      s sc ρ H anti null original'
  have sum := measures.2.2.2.2.2.2.2.2.1
  have Mp := measures.2.2.2.2.2.2.2.2.2
  let U' : Set M := {x |s x<0}
  have split : A.volume.restrict U+A.volume.restrict U'=A.volume := by
    rw [side]
    exact sum
  have MP : MeasurePreserving ρ (A.volume.restrict U) (A.volume.restrict U') := by
    rw [side]
    exact Mp
  have τe (n : ℕ) (x : M) (hx : x∈U) : τ n (ρ x)=τ n x := by
    change actualOriginalGrowingEpsilon n * actualPhysicalSpinWeight (D.height (ρ x)) =
      actualOriginalGrowingEpsilon n * actualPhysicalSpinWeight (D.height x)
    rw [height x hx]
  have τlim (n : ℕ) (i : I) : Tendsto (τ n) (D.markedEndFilter i) (𝓝 0) :=
    actual_spin_the_regularization_of_the_true_end_height_vanishes_at_every_original_infinite_face D i n
  have tR (x : M) (hx : x∈U) : t x≤1 :=
    ((G.actual_true_threshold_bound_from_its_existing_original_lapse_price ⟨x,hx⟩).2).trans (by norm_num)
  have bothBound (i : I) : ∃ c : ℝ,0≤c ∧ ∀ᶠ x in D.markedEndFilter i,x∈U→
      |actualDoubleSwitchedPairing (A:=A) e D.height x|≤c ∧
      |actualDoubleSwitchedPairing (A:=A) z D.height x|≤c := by
    let c := Classical.choose (bounds i)
    have hc := Classical.choose_spec (bounds i)
    refine ⟨c,hc.1,hc.2.mono (fun x h xu=>?_ )⟩
    let q : U := ⟨x,xu⟩
    have ee := actual_spin_original_diagonal_pairing_is_the_intrinsic_pairing_on_the_true_open_half U Uo D.height E faceE q
    have zz := actual_spin_original_diagonal_pairing_is_the_intrinsic_pairing_on_the_true_open_half U Uo D.height Z faceZ q
    exact ⟨ee.symm ▸ (h xu).1,zz.symm ▸ (h xu).2⟩
  have rim₀ (n : ℕ) (i : I) (h : ∀ᶠ x in D.markedEndFilter i,x∈U) :
      Tendsto (actualOneNativeDiagonalGrowingRim F (τ n) t D.height e z (τs n) (τp n) sm sym ψ₀ S₀)
        (D.markedEndFilter i) (𝓝 0) := by
    apply (rim n i h).congr'
    filter_upwards [h] with x hx
    let q : U := ⟨x,hx⟩
    have ee := actual_spin_original_diagonal_pairing_is_the_intrinsic_pairing_on_the_true_open_half U Uo D.height E faceE q
    have zz := actual_spin_original_diagonal_pairing_is_the_intrinsic_pairing_on_the_true_open_half U Uo D.height Z faceZ q
    have e₁ := actual_spin_original_diagonal_pairing_is_the_intrinsic_pairing_on_the_true_open_half U Uo D.height E (fun _=>0) q
    have z₁ := actual_spin_original_diagonal_pairing_is_the_intrinsic_pairing_on_the_true_open_half U Uo D.height Z (fun _=>0) q
    unfold actualOneNativeDiagonalGrowingRim
    have re : actualDoubleSwitchedPairing (A:=A) e₀ D.height q.val =
        actualDoubleSwitchedPairing (A:=A) e D.height q.val := e₁.trans ee.symm
    have rz : actualDoubleSwitchedPairing (A:=A) z₀ D.height q.val =
        actualDoubleSwitchedPairing (A:=A) z D.height q.val := z₁.trans zz.symm
    change pairedNormalFlux ((F.markedPhysicalSpinRegularizer (τ n) ψ₀ q.val)^2)
      0 (t q.val) (actualDoubleSwitchedPairing (A:=A) e₀ D.height q.val)
        (actualDoubleSwitchedPairing (A:=A) z₀ D.height q.val) -
        (F.markedSpinEnergyDivergenceField (τ n) ψ₀ (τs n) (τp n) S₀ sm sym).pairing D.height q.val =
      pairedNormalFlux ((F.markedPhysicalSpinRegularizer (τ n) ψ₀ q.val)^2)
      0 (t q.val) (actualDoubleSwitchedPairing (A:=A) e D.height q.val)
        (actualDoubleSwitchedPairing (A:=A) z D.height q.val) -
        (F.markedSpinEnergyDivergenceField (τ n) ψ₀ (τs n) (τp n) S₀ sm sym).pairing D.height q.val
    rw [re,rz]
  run_tac do
    dbg_trace "growing: original seed rim comparison paid"
    pure ()
  have rims (n : ℕ) (i : I) :
      Tendsto (actualDoubleCutoffSpinSwitchDifference (j n) (J n) D.height) (D.markedEndFilter i) (𝓝 0) := by
    let c := Classical.choose (bothBound i)
    have cb := (Classical.choose_spec (bothBound i)).2
    exact D.actual_a_compact_correction_of_an_original_supported_seed_pays_the_exact_growing_double_rim_in_original_order
      F U ρ sep height (τ n) t tR e z (τe n) (τlim n) (τs n) (τp n) sm sym ψ₀ (η n) S₀ (ηs n).1 (Ψ n)
        (ηs n).2 supp i (ends i) c cb (rim₀ n i)
  run_tac do
    dbg_trace "growing: true corrected rim paid"
    pure ()
  let W : ActualSingleHalfGrowingLedger D U ρ J source :=
    D.actual_growing_original_order_book_from_its_one_weak_law_and_the_single_true_rim_cancellation
    U ρ J source d j stokes compatible rims (fun n x hx=>(costs n ⟨x,hx⟩).1)
  have τc (n : ℕ) : Continuous (τ n) :=
    (NNReal.continuous_coe.comp D.markedWeight_continuous).const_mul _
  have srcM (n : ℕ) : Measurable (source n) :=
    (ActualC30RMarkedSpinLift.actual_growing_source_is_same_continuous_physical_scalar F (τ n) R (ψ n) (Ψ n) sm Rc
      (τc n) (τs n) (τp n)).measurable
  have m (n : ℕ) : Measurable (W.folded n) := by
    have a : Measurable (actualDoubleSwitchedBulk (d n) (J n) (source n)) :=
      ((srcM n).add (J n).divContinuous.measurable).sub (dm n)
    exact a.add (a.comp MP.measurable)
  have even (n : ℕ) (x : M) (hx : x∈U) : D.markedCutoff n (ρ x)=D.markedCutoff n x :=
    congrArg (actualSpinSmoothTailCutoff (actualC30RSpinCutoffScale n)) (height x hx)
  run_tac do
    dbg_trace "growing: entering integral budget"
    pure ()
  have finalBudget := W.actual_growing_same_folded_source_controls_all_core_prices
    Uo.measurableSet split MP even compatible V endVol srcI srcSmall (fun _ : Unit=>U)
    (fun _=>Uo.measurableSet) (fun _=>subset_rfl) (fun _=>W.folded) (fun _=>1)
    (fun _=>zero_le_one) (fun _ n=>(m n).aestronglyMeasurable)
    (fun _ n x hx=>⟨W.folded_nonnegative n x hx,by rw [one_mul]⟩) ()
  run_tac do
    dbg_trace "growing: returning final native budget"
    let g ← (← Lean.Elab.Tactic.getMainGoal).getDecl
    let free := (Lean.collectFVars {} g.type).fvarIds
    let locals := g.lctx.getFVarIds
    for id in free do
      if !locals.contains id then
        dbg_trace ("missing proof target local " ++ toString id.name)
    pure ()
  refine Exists.intro η ?_
  refine Exists.intro Ψ ?_
  refine Exists.intro W ?_
  refine And.intro ηs ?_
  refine And.intro tails ?_
  have integ (n : ℕ) : Measurable (W.folded n) ∧ IntegrableOn (W.folded n) U A.volume :=
    And.intro (m n) (finalBudget.1 n)
  refine And.intro integ (And.intro finalBudget.2.2 ?_)
  intro n x
  have C := costs n x
  exact ⟨C.1,C.2.1,C.2.2.2.2.1,C.2.2.2.2.2⟩

#print axioms ActualSpinEndHeightCover.actual_one_growing_seed_and_the_same_ordinary_maxwell_half_produce_the_genuine_weighted_corrections_and_their_entire_unreflected_price
end
end EMClassification.Tod3.SpinEnd
