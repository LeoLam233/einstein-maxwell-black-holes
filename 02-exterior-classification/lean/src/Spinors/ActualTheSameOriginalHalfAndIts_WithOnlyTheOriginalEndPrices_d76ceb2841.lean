import integration_tod3.SpinActualTheOneRealDoubleAndItsOwnADMGrowthGiveTheOriginalZeroGaussDefectWithoutAnyIndependentSeedDensityOrAnchor
import integration_tod3.SpinActualOneOriginalHalfAndItsRealMetricReflectionPayEveryGlobalHeightCurvatureAndVolumeBudget

/-!
An entire doubled Dirac argument on the one physical original Gauss book.
The copy contributes no independent geometry or electromagnetic input.
The very same labelled geometric reflection determines on which half
an end lies, preserves the true height gradient and volume, and pays
the scalar-curvature budget. The positive ADM tail uses the true
Gauss threshold cap, not an extra asymptotic assumption on that cap.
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

theorem ActualSpinEndHeightCover.actual_one_physical_original_ADM_end_and_its_own_measured_half_give_the_original_zero_defect_without_copied_end_prices_or_a_prescribed_spin_sequence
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
    (V : ℝ) (V₀ : 0≤V)
    (vol : ∀(i : I) (n : ℕ),2≤n→
      A.volume {x : M | x∈U ∧ x∈D.tail i ∧ D.height x∈Icc (n:ℝ) ((n:ℝ)+1)}≤ENNReal.ofReal V)
    (curv : ∀i,∃ T C : ℝ,∀x∈U∩D.tail i,T≤D.height x→
      |actualNativeFullScalarCurvature (A.metric x) (A.chart x x)|≤C)
    (grad : ∀i,∃ T c : ℝ,∀x∈U∩D.tail i,T≤D.height x→
      F.physicalScalarGradientLength D.height x≤c)
    (carry : ∀i,∃(k : Bool) (j : I) (T : ℝ),∀x∈D.tail i,T≤D.depth i x→
      (if k then ρ else Homeomorph.refl M) x∈U∩D.tail j)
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
  have endSide (j : I) :
      (∀ᶠ x in D.markedEndFilter j,x∈U) ∨ (∀ᶠ x in D.markedEndFilter j,x∉U) := by
    obtain ⟨k,j',T,h⟩ := carry j
    cases k with
    | false =>
      left
      apply (D.eventually_on_same_marked_end j _).2
      exact ⟨T,fun x hx ht=>(h x hx ht).1⟩
    | true =>
      right
      apply (D.eventually_on_same_marked_end j _).2
      refine ⟨T,fun x hx ht xu=>?_⟩
      have xr : ρ x∈U := (h x hx ht).1
      rw [side] at xu xr
      have xs : 0<s x := xu
      have rs : 0<s (ρ x) := xr
      rw [anti x] at rs
      linarith
  have sidePrice : ∀ᶠx in D.markedEndFilter i,t x≤4/5 := by
    apply (D.eventually_on_same_marked_end i _).2
    exact ⟨0,fun x hx _=>(G.actual_true_threshold_bound_from_its_existing_original_lapse_price ⟨x,iU hx⟩).2⟩
  obtain ⟨b,W,R,_,_,Rp,native,v,rb⟩ :=
    D.actual_one_original_open_half_and_its_geometric_reflection_give_its_intrinsic_height_gradient_and_all_doubled_end_volume_and_curvature_prices
      F inverse sm sym pos ρ H height U Uo mark sign marked V V₀ vol curv grad carry
  exact D.actual_one_unmodified_ADM_tail_and_its_own_inward_double_produce_zero_original_Gauss_defect_and_the_improved_spinors_without_prescribing_a_seed_density_or_anchor
    F B inverse sm sym pos U Uo ρ H inv height mark sign marked t s G G₁ compatible
      sc ss side anti original null ι cover fixed R Rp rb b W native v endSide bounds ic clock seeds zero jet
      p i hp iU Λ Ls Lp μ mp Rc k C K kp C₀ K₀ rad outer lc metric optjet sidePrice price
      Hᵣ Bᵣ Bᵣ₀ wc dc np endSequence endN pFar

#print axioms ActualSpinEndHeightCover.actual_one_physical_original_ADM_end_and_its_own_measured_half_give_the_original_zero_defect_without_copied_end_prices_or_a_prescribed_spin_sequence
end
end EMClassification.Tod3.SpinEnd
