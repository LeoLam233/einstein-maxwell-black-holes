import integration_tod3.SpinActualOneSidedCompactTailCancellation
import integration_tod3.SpinActualMarkedPhysicalExhaustion

/-! Exhaustion on the unreflected actual body. A single true spinor pays
both the original transport square and the positive annulus cost. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic SwitchedFlux
open scoped Topology ContDiff BigOperators NNReal Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_marked_one_sided_compact_physical_transport_inequality
    {I : Type*} [Fintype I] [ChartedSpace SpaceModel M] [IsManifold CutModel ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] [T2Space M]
    [LocallyCompactSpace M] [NormalSpace M] [SigmaCompactSpace M]
    (D : ActualSpinEndHeightCover M I)
    (F : ActualC30RMarkedSpinLift A) (τ t R : M→ℝ)
    (ψ : ∀ x,F.PhysicalFiber x) (Ψ : F.SmoothSection ψ)
    (ψK : IsCompact (F.sectionSupport ψ))
    (τS : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x)
    (ts : restActualSpatialWrittenSmooth A t) (tR : ∀ x,0≤t x ∧ t x≤1)
    (E ZF : RestActualSpatialDivergenceField A)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (supply : ℝ) (τr : ∀ x,τ x=supply/(1+D.height x)^2)
    (endBound : ∀ i,∃ R C : ℝ,0≤C∧∀ x∈D.tail i,R≤D.depth i x→
      |E.pairing D.height x|≤C ∧ |ZF.pairing D.height x|≤C)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (pos : ∀ p y,y∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (V : ℝ) (endVolume : ∀ (i : I) (k : ℕ),
      A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}≤ENNReal.ofReal V)
    (srcI : Integrable (F.markedSameSpinBookSource τ R ψ) A.volume)
    (r : M→ℝ) (rm : AEStronglyMeasurable r A.volume)
    (U : Set M) (Um : MeasurableSet U) (vm : AEStronglyMeasurable
      (fun x=>(F.markedPhysicalSpinRegularizer τ ψ x)^2) (A.volume.restrict U))
    (d : ℝ) (dp : 0<d) :
    let v := F.markedPhysicalSpinRegularizer τ ψ
    let J := F.markedSpinEnergyDivergenceField τ ψ τS τ₀ Ψ smooth sym
    let K := actualZeroSpatialDivergenceField A
    let W := actualPairedWrittenPhysicalSwitch v (fun _=>0) t
      (F.actual_marked_positive_regularizer_written_smooth τ ψ τS τ₀ Ψ).1
      (fun _=>contDiffOn_const) ts E ZF sym tr
    let src := F.markedSameSpinBookSource τ R ψ
    let bulk := actualPhysicalPairedBulk W J K src
    (∀ x,0≤r x ∧ r x≤bulk x) →
    (∀ x∈U,d*(v x)^2≤bulk x) →
    Integrable bulk A.volume ∧
      (∫ x,bulk x ∂A.volume)≤∫ x,|src x| ∂A.volume ∧
      Integrable r A.volume ∧
      (∫ x,r x ∂A.volume)≤(∫ x,|src x| ∂A.volume) ∧
      IntegrableOn (fun x=>(v x)^2) U A.volume ∧
      (∫ x in U,(v x)^2 ∂A.volume)≤d⁻¹*(∫ x,|src x| ∂A.volume) := by
  intro v J K W src bulk price pay
  have h00 (x : M) : 0≤bulk x := (price x).1.trans (price x).2
  have L := actual_paired_boundary_from_real_endwise_cancellations D W J K compatible V endVolume
    (actual_marked_one_compact_test_has_real_endwise_zero_difference D F τ t ψ Ψ ψK τS τ₀
      ts tR E ZF sym tr smooth supply τr endBound)
  obtain ⟨bi,bd⟩ := actual_marked_physical_nonnegative_spin_bulk_after_exhaustion
    D W J K src srcI compatible pos h00 L
  have Ir : Integrable r A.volume := bi.mono' rm (Eventually.of_forall fun x=>
    (Real.norm_of_nonneg (price x).1).le.trans (price x).2)
  have lo (x : M) (hx : x∈U) : (v x)^2≤d⁻¹*bulk x := by
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ dp).2
    rw [mul_comm]
    exact pay x hx
  have bU : IntegrableOn (fun x=>d⁻¹*bulk x) U A.volume :=
    (bi.const_mul d⁻¹).mono_measure Measure.restrict_le_self
  have Uv : IntegrableOn (fun x=>(v x)^2) U A.volume := by
    apply bU.mono' vm
    -- The physical annulus is an actual measurable set.
    filter_upwards [ae_restrict_mem (μ:=A.volume) Um] with x hx
    exact (Real.norm_of_nonneg (sq_nonneg (v x))).le.trans (lo x hx)
  refine ⟨bi,bd,Ir,(integral_mono Ir bi (fun x=>(price x).2)).trans bd,Uv,?_⟩
  refine (integral_mono_ae Uv bU ((ae_restrict_mem (μ:=A.volume) Um).mono lo)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    ((setIntegral_le_integral bi (Eventually.of_forall h00)).trans bd) (inv_nonneg.mpr dp.le)

#print axioms actual_marked_one_sided_compact_physical_transport_inequality
end
end EMClassification.Tod3.SpinEnd