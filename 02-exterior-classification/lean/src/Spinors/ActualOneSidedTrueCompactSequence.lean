import integration_tod3.SpinActualOneSidedCompactBudget
import integration_tod3.SpinActualMarkedAnnihilatorCompactPreparation

/-! No compact face: run the actual one-sided C30R book with
w=0. The tested original E₊ transport comes from its own smooth
compact Dirac corrections and its own small source. No sign
gap H(1)>0 is needed, so the equality models are not excluded. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology ContDiff BigOperators NNReal Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16800000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  {A : ActualSpatialMetricAtlas M}

structure ActualUnreflectedPhysicalPairedGeometry
    (t R : M→ℝ) (E Z : RestActualSpatialDivergenceField A) where
  S : M→ActualPairSlot
  fE : M→V3
  X : M→V3
  db : M→V3
  b : M→ℝ
  divE : M→ℝ
  divc : M→ℝ
  sigma : M→ℝ
  sign : ∀ x,sigma x=1 ∨ sigma x= -1
  threshold : ∀ x,t x=(S x).t
  curvature : ∀ x,R x=actualNativeFullScalarCurvature (A.metric x) (A.chart x x)
  electric : ∀ x,(E.vector x (A.chart x x)).ofLp=
    (actualSpinFrame (A.metric x (A.chart x x))).mulVec (EStar (S x) (fE x) (b x))
  rotation : ∀ x,(Z.vector x (A.chart x x)).ofLp=
    (actualSpinFrame (A.metric x (A.chart x x))).mulVec (cross3 (X x) (S x).c)
  mix : ∀ x,sq3 (X x)+(b x)^2=(S x).W₀
  dbExact : ∀ x,db x=(- (S x).n) • (S x).magnetic-cross3 (X x) (fE x)
  divExact : ∀ x,divE x=dot3 (S x).c (db x)
  divCurvatureZero : ∀ x,divc x=0
  electricStarDiv : ∀ x,E.divergence x=divE x-(dot3 (db x) (S x).c+b x*divc x)/2
  GaussSame : ∀ x,halfScalarCurvature (S x) (fE x) (X x) (b x) (Z.divergence x)=R x/2

omit [ChartedSpace SpaceModel M] [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] in
theorem ActualUnreflectedPhysicalPairedGeometry.actual_own_pointwise_book_controls_exact_EPlus
    {t R : M→ℝ} {E Z : RestActualSpatialDivergenceField A}
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z)
    (F : ActualC30RMarkedSpinLift A) (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x)
    (τS : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x)
    (Ψ : F.SmoothSection ψ) (ts : restActualSpatialWrittenSmooth A t)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (mark : ∀ x,F.coframe x=ᶠ[𝓝 (A.chart x x)]
      (fun y=>actualPhysicalOrientedSpinCoframe (G.sigma x) (A.metric x y))) :
    let v := F.markedPhysicalSpinRegularizer τ ψ
    let J := F.markedSpinEnergyDivergenceField τ ψ τS τ₀ Ψ sm sym
    let K := actualZeroSpatialDivergenceField A
    let W := actualPairedWrittenPhysicalSwitch v (fun _=>0) t
      (F.actual_marked_positive_regularizer_written_smooth τ ψ τS τ₀ Ψ).1 (fun _=>contDiffOn_const) ts E Z sym tr
    let src := F.markedSameSpinBookSource τ R ψ
    let P := actualPhysicalPairedBulk W J K src
    let r := actualPhysicalTransportSquare v E Z
    ∀ x,0≤r x ∧ r x≤P x ∧ (v x)^2*defectQuadratic (G.S x)≤defectWeight (G.S x) 1*P x := by
  intro v J K W src P r x
  exact actual_one_sided_physical_book_pays_original_transport F R t τ ψ τS τ₀ Ψ ts E Z sym pos tr sm
    x x (A.memSource x) (G.sigma x) (G.sign x) (mark x) (G.curvature x) (G.S x) (G.fE x) (G.X x)
    (G.db x) (G.b x) (G.divE x) (G.divc x) (G.threshold x) (G.electric x) (G.rotation x)
    (G.mix x) (G.dbExact x) (G.divExact x) (G.divCurvatureZero x) (G.electricStarDiv x) (G.GaussSame x)

variable [IsManifold CutModel ∞ M] [T2Space M] [LocallyCompactSpace M] [NormalSpace M] [SigmaCompactSpace M]

theorem ActualSpinEndHeightCover.actual_unreflected_same_compact_source_pays_own_EPlus_transport
    (D : ActualSpinEndHeightCover M I)
    (F : ActualC30RMarkedSpinLift A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (t R : M→ℝ) (E Z : RestActualSpatialDivergenceField A)
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z)
    (ts : restActualSpatialWrittenSmooth A t) (tR : ∀ x,0≤t x ∧ t x≤1)
    (sy : ∀ p y,y∈(A.chart p).target→∀ i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (mark : ∀ x,F.coframe x=ᶠ[𝓝 (A.chart x x)]
      (fun y=>actualPhysicalOrientedSpinCoframe (G.sigma x) (A.metric x y)))
    (endBound : ∀ i,∃ R C : ℝ,0≤C∧∀ x∈D.tail i,R≤D.depth i x→
      |E.pairing D.height x|≤C ∧ |Z.pairing D.height x|≤C)
    (V : ℝ) (endVol : ∀ (i : I) (k : ℕ),A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}
      ≤ENNReal.ofReal V)
    (ξ : ∀ x,F.PhysicalFiber x) :
    let τ := D.markedRegularizer
    let ψ := fun n=>F.actualSquaredCutoffTest (D.markedCutoff n) ξ
    let src := fun n=>ActualC30RFullCutoff.source F (D.markedCutoff n) (τ n) R ξ
    let v := fun n=>F.markedPhysicalSpinRegularizer (τ n) (ψ n)
    let r := fun n=>actualPhysicalTransportSquare (v n) E Z
    (∀ n,F.SmoothSection (ψ n) ∧ IsCompact (F.sectionSupport (ψ n))) →
    (∀ n,Integrable (src n) A.volume) →
    Tendsto (fun n=>∫ x,|src n x| ∂A.volume) atTop (𝓝 0) →
    (∀ n,Integrable (r n) A.volume) ∧
    (∀ n,(∫ x,r n x ∂A.volume)≤∫ x,|src n x| ∂A.volume) ∧
    Tendsto (fun n=>∫ x,r n x ∂A.volume) atTop (𝓝 0) := by
  intro τ ψ src v r Ψ si sl
  have sy' (p : M) (y : SpaceModel) (hy : y∈(A.chart p).target) :
      (A.metric p y).transpose=A.metric p y := by
    ext i j
    exact sy p y hy j i
  have tr (p q x : M) (hx : x∈(A.chart p).source∩(A.chart q).source) :
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x) := by
    have y : A.chart p x∈A.spinOverlap p q := by
      refine ⟨(A.chart p).map_source hx.1,?_⟩
      change (A.chart p).symm (A.chart p x)∈(A.chart q).source
      rw [(A.chart p).left_inv hx.1]
      exact hx.2
    exact ((sm p q).contDiffAt ((A.spinOverlap p q).isOpen.mem_nhds y)).of_le (by simp)
  have τr (n : ℕ) (x : M) : τ n x=(actualC30RSpinCutoffScale n)⁻¹/(1+D.height x)^2 := by
    unfold τ ActualSpinEndHeightCover.markedRegularizer ActualSpinEndHeightCover.markedWeight actualPhysicalSpinWeight
    rfl
  have τS (n : ℕ) : ActualC30RMarkedSpinLift.SmoothRealScalar A (τ n) :=
    fun p=>contDiffOn_const.mul ((D.markedWeight_written_smooth inverse) p)
  have pay (n : ℕ) : Integrable (r n) A.volume ∧ (∫ x,r n x ∂A.volume)≤∫ x,|src n x| ∂A.volume := by
    let vS := (F.actual_marked_positive_regularizer_written_smooth (τ n) (ψ n) (τS n)
      (D.actual_markedRegularizer_positive n) (Ψ n).1).1
    let W := actualPairedWrittenPhysicalSwitch (v n) (fun _=>0) t vS (fun _=>contDiffOn_const) ts E Z sy' tr
    let J := F.markedSpinEnergyDivergenceField (τ n) (ψ n) (τS n) (D.actual_markedRegularizer_positive n)
      (Ψ n).1 sm sy'
    let K := actualZeroSpatialDivergenceField A
    let P := actualPhysicalPairedBulk W J K (src n)
    have use (x : M) : 0≤r n x ∧ r n x≤P x :=
      let w := G.actual_own_pointwise_book_controls_exact_EPlus F (τ n) (ψ n) (τS n)
        (D.actual_markedRegularizer_positive n) (Ψ n).1 ts sy' pos tr sm mark x
      ⟨w.1,w.2.1⟩
    have cut := actual_marked_one_compact_test_has_real_endwise_zero_difference D F (τ n) t
      (ψ n) (Ψ n).1 (Ψ n).2 (τS n) (D.actual_markedRegularizer_positive n) ts tR E Z sy' tr sm
      (actualC30RSpinCutoffScale n)⁻¹ (τr n) endBound
    have ends := actual_paired_boundary_from_real_endwise_cancellations D W J K compatible V endVol cut
    obtain ⟨PI,PL⟩ := actual_marked_physical_nonnegative_spin_bulk_after_exhaustion D W J K (src n)
      (si n) compatible pos (fun x=>(use x).1.trans (use x).2) ends
    have ri : Integrable (r n) A.volume := PI.mono'
      (actual_physicalTransportSquare_continuous (v n) vS E Z).aestronglyMeasurable
      (Eventually.of_forall fun x=>by rw [Real.norm_of_nonneg (use x).1]; exact (use x).2)
    exact ⟨ri,(integral_mono ri PI (fun x=>(use x).2)).trans PL⟩
  refine ⟨fun n=>(pay n).1,fun n=>(pay n).2,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds sl
  · refine Eventually.of_forall fun n=>integral_nonneg fun x=>?_
    let w := (actualPhysicalTransportVector (v n) E Z x (A.chart x x)).ofLp
    change 0≤spinPhysicalQuadratic (A.metric x (A.chart x x)) w
    by_cases w0 : w=0
    · rw [w0]
      simp [spinPhysicalQuadratic]
    · exact (pos x (A.chart x x) ((A.chart x).map_source (A.memSource x)) w w0).le
  · exact Eventually.of_forall fun n=>(pay n).2

#print axioms ActualUnreflectedPhysicalPairedGeometry.actual_own_pointwise_book_controls_exact_EPlus
#print axioms ActualSpinEndHeightCover.actual_unreflected_same_compact_source_pays_own_EPlus_transport
end
end EMClassification.Tod3.SpinEnd