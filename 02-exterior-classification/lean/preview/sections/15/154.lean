import TOD2_C30R_ACTUAL_THE_SAME_MEASURED_DIRAC_SEQUENCE_GIVES_ZERO_ORIGINAL_GAUSS_DEFECT_AND_THE_EXACT_ELECTRIC_GRADIENT_WITH_THE_IMPROVED_PHYSICAL_SPINORS_M426_R2
import integration_tod3.SpinActualTheSameOriginalADMAnnulusAnchorsTheTrueGrowingDoubleFromItsFoldedNativeTransport
import integration_tod3.SpinActualOneDoubledGrowingBudgetAndSamePhysicalAnnulusProduceAllOriginalDiracCoreCertificatesR2

/-!
The original polar shell forces a strictly positive amount of the
same unreflected spin sequence from the actual common folded
transport price. The sequence restricted to the actual original
open half then pays all its physical cores and erases the same
Gauss defect. Neither an independent positive core-mass hypothesis
nor a second Dirac solve enters this composition.
-/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic SpinClifford SpinWeak
  SwitchedFlux SpinRegularization SpinCompactness Recovery SpatialChartCovariance
open scoped Topology ContDiff Matrix Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 20000000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [T2Space M] [LocallyCompactSpace M] {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_one_original_ADM_annulus_and_the_same_unbroken_folded_price_produce_zero_physical_Gauss_defect_and_the_improved_original_spinors
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (inverse : ∀p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (sm : ∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀p y,y∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (Uc : IsPreconnected U)
    (mark : M→ℝ) (sign : ∀x,mark x=1 ∨ mark x= -1)
    (marked : ∀p y,y∈(A.chart p).target→F.coframe p=ᶠ[𝓝 y](fun v=>actualPhysicalOrientedSpinCoframe (mark p) (A.metric p v)))
    (t : U→ℝ) (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (G : ActualUnreflectedPhysicalPairedGeometry t (actualSpatialAtlasScalarCurvature A ∘ Subtype.val) E Z)
    (G₁ : ActualHorizontalPairedFirstGeometry G)
    (wc : Continuous (fun x=>commonDefectWeight (G.S x)))
    (dc : Continuous (fun x=>defectQuadratic (G.S x)))
    (C : ActualMarkedOneSidedRays (A:=A) D U
      (actualOriginalNativeTransportEPlusOnTheChosenHalf A (Homeomorph.refl M) U Uo E Z) GraphUnitSphere actualSpinAngularMeasure)
    (p : M) (i : I) (map : C.map=actualMarkedPolarRayMap A p)
    (ψ₀ : ∀x,F.PhysicalFiber x) (ψ : ℕ→(∀x,F.PhysicalFiber x)) (Ψ : ∀n,F.SmoothSection (ψ n))
    (Λ : M→ℝ) (tag : ∀a,∀ᶠr in atTop,C.map (a,r)∈D.tail i ∧ D.depth i (C.map (a,r))=r)
    (tailSame : ∀n,∀ᶠx in D.markedEndFilter i,ψ n x=ψ₀ x)
    (seed : ∀ᶠx in D.markedEndFilter i,F.squaredNorm (ψ₀ x)=(Λ x)^2)
    (Λlim : ∀a,Tendsto (fun r=>Λ (C.map (a,r))*Real.exp (-r)) atTop (𝓝 1))
    (K₀ : ℝ) (Ed : ∀a,IntegrableOn (fun r=>C.electric a r-1) (Ici C.s₀))
    (Eprice : ∀a,(∫ r in Ici C.s₀,|C.electric a r-1|)≤K₀)
    (tail : ∀y : SpaceModel,Real.exp C.s₀≤‖y‖→y∈A.halfWrittenTarget U p)
    (Kᵣ : ℝ) (kp : 0≤Kᵣ)
    (slots : ∀y : SpaceModel,Real.exp C.s₀≤‖y‖→∀j k,|(‖y‖^2 • A.metric p y) j k|≤Kᵣ)
    (electric : ∀a r,C.s₀≤r→
      let y := actualSpinPolarLog (a,r)
      actualNativeElectricCoefficient (A.metric p)
        (actualOriginalNativeTransportEPlusOnTheChosenHalf A (Homeomorph.refl M) U Uo E Z p) y y=2*C.electric a r)
    (ρ : M→M) (P : ℕ→M→ℝ) (Pm : ∀n,Measurable (P n)) (P₀ : ∀n x,x∈U→0≤P n x)
    (PI : ∀n,IntegrableOn (P n) U A.volume) (PL : Tendsto (fun n=>∫ x in U,P n x ∂A.volume) atTop (𝓝 0))
    (np : ∀x,0<(G.S x).n) (endSequence : ℕ→U)
    (endN : Tendsto (fun n=>(G.S (endSequence n)).n) atTop (𝓝 0))
    (pFar : ∃x,0<(G.S x).p) :
    let τ := actualOriginalGrowingTau D
    let τs := actual_spin_the_original_growing_weight_is_smooth_in_the_same_physical_metric_coordinates D inverse
    let τp := actual_spin_the_original_growing_weight_on_the_same_end_is_everywhere_positive D
    let f := fun n=>F.markedPhysicalSpinRegularizer (τ n) (ψ n)
    let J := fun n=>F.markedSpinEnergyDivergenceField (τ n) (ψ n) (τs n) (τp n) (Ψ n) sm sym
    (∀n (x : U),
      F.markedSameSpinBookCost (τ n) (actualSpatialAtlasScalarCurvature A) (ψ n) (J n) x.val≤P n x.val ∧
      actualPhysicalTransportSquare (f n ∘ Subtype.val) E Z x≤150*P n x.val ∧
      ((f n x.val)^2+(f n (ρ x.val))^2)*defectQuadratic (G.S x)≤
        (195*commonDefectWeight (G.S x))*P n x.val) →
    let C₀ := A.restrictOpen U Uo
    let F₀ := F.restrictOpenPhysical U Uo
    let u := fun x=>Real.log ((G.S x).p+(G.S x).n)
    ∃ W : ActualOneOriginalGrowingDiracSequence F₀,
      W.τ=(fun n=>τ n ∘ Subtype.val) ∧ W.ψ=(fun n=>F.restrictPhysicalSection U Uo (ψ n)) ∧
      (∀n x,W.price n x=P n x.val) ∧
      (∀x,defectQuadratic (G.S x)=0) ∧
      (∀x,G₁.K x=0 ∧ E.divergence x=0) ∧
      ∀x,Nonempty (ActualLocalImprovedLimitAtPoint C₀ u x) := by
  classical
  intro τ τs τp f J prices C₀ F₀ u
  have sy (x : M) (y : SpaceModel) (hy : y∈(A.chart x).target) (j k : Ix3) :
      A.metric x y j k=A.metric x y k j := congrFun (congrFun (sym x y hy) k) j
  let K := actualRegisteredClosedLogAnnulus A p C.s₀
  have ann : IsCompact K ∧ K⊆U ∧ ∃ γ : ℝ,0<γ ∧
      ∀ᶠ n in atTop,γ≤F.actualGrowingCoreUnscaledL2 (A.volume.restrict K) (τ n) (ψ n) :=
    D.actual_the_original_ADM_polar_shell_anchors_the_same_growing_double_sections_from_the_one_original_folded_transport_price
    F inverse sm sy pos U Uo E Z C p i map ψ₀ ψ Ψ Λ tag tailSame seed Λlim K₀ Ed Eprice tail Kᵣ kp slots electric
      P PI PL (fun n x=>(prices n x).2.1)
  run_tac do
    dbg_trace "same original ADM annulus paid"
    pure ()
  have Kc : IsCompact K := ann.1
  have Ku : K⊆U := ann.2.1
  let γ : ℝ := Classical.choose ann.2.2
  have γs := Classical.choose_spec ann.2.2
  have certificate : ∃ W : ActualOneOriginalGrowingDiracSequence F₀,
      W.τ=(fun n=>τ n ∘ Subtype.val) ∧ W.ψ=(fun n=>F.restrictPhysicalSection U Uo (ψ n)) ∧
      (∀n x,W.price n x=P n x.val) ∧
      ∀x,Nonempty (ActualOneOriginalDiracSequenceCoreAt (A:=C₀) F₀ W G.S (actualPhysicalTransportNativeEPlus E Z) x) :=
    actual_spin_one_growing_double_price_and_its_genuine_original_annulus_construct_the_same_physical_dirac_sequence_on_every_original_open_core
    F τ ψ τs τp Ψ sm sym pos U Uo Uc mark sign marked t G K Kc Ku γ γs.1 γs.2 P Pm P₀ PI PL wc dc ρ prices
  run_tac do
    dbg_trace "same original measured cores paid"
    pure ()
  let W : ActualOneOriginalGrowingDiracSequence F₀ := Classical.choose certificate
  have Wdata := Classical.choose_spec certificate
  have sy₀ (x : U) (y : SpaceModel) (hy : y∈(C₀.chart x).target) (j k : Ix3) :
      C₀.metric x y j k=C₀.metric x y k j := by
    have h : y∈A.halfWrittenTarget U x.val := A.restrictOpenChart_target U Uo x ▸ hy
    exact sy x.val y h.1 j k
  have pos₀ (x : U) (y : SpaceModel) (hy : y∈(C₀.chart x).target) (v : Tangent) (vn : v≠0) :
      0<spinPhysicalQuadratic (C₀.metric x y) v := by
    have h : y∈A.halfWrittenTarget U x.val := A.restrictOpenChart_target U Uo x ▸ hy
    exact pos x.val y h.1 v vn
  let _ : LocallyCompactSpace U := Uo.locallyCompactSpace
  let _ : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp Uc
  have rig : (∀x,defectQuadratic (G.S x)=0) ∧ (∀x,G₁.K x=0 ∧ E.divergence x=0) ∧
      ∀x,Nonempty (ActualLocalImprovedLimitAtPoint C₀ u x) :=
    kn_actual_the_single_native_Dirac_sequence_for_the_same_Gauss_book_produces_both_zero_defect_and_the_improved_logarithmic_spinors_for_the_actual_original_quotient
    (isPreconnected_univ (α:=U)) G G₁ sy₀ pos₀ np endSequence endN pFar F₀ W Wdata.2.2.2
  exact ⟨W,Wdata.1,Wdata.2.1,Wdata.2.2.1,rig.1,rig.2.1,rig.2.2⟩

#print axioms ActualSpinEndHeightCover.actual_one_original_ADM_annulus_and_the_same_unbroken_folded_price_produce_zero_physical_Gauss_defect_and_the_improved_original_spinors
end
end EMClassification.Tod3.SpinEnd
