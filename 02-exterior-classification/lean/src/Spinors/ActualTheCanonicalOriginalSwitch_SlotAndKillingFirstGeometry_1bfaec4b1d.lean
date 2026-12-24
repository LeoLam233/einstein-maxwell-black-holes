import integration_tod3.SpinActualTheSameOriginalHorizontalGaussBookAndKillingDerivativesGenerateTheNativeThresholdFirstJet

/-! This is the local input to the folded scalar estimate, computed on the
same horizontal section as the true original Maxwell book. The density is
the exact written switched divergence, not an independently fitted scalar.
The three scalar differentials are the ordinary native coordinate
differentials in the actual physical Cholesky frame. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology ContDiff BigOperators Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5900000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem ActualHorizontalPairedFirstGeometry.actual_registered_switched_divergence_reads_the_entire_native_original_paired_slot
    {t R : M→ℝ} {E Z : RestActualSpatialDivergenceField A}
    {G : ActualUnreflectedPhysicalPairedGeometry t R E Z}
    (K : ActualHorizontalPairedFirstGeometry G)
    (v w : M→ℝ) (vs : restActualSpatialWrittenSmooth A v)
    (ws : restActualSpatialWrittenSmooth A w) (ts : restActualSpatialWrittenSmooth A t)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (x : M) :
    let B := actualPairedWrittenPhysicalSwitch v w t vs ws ts E Z sym tr
    let S := G.S x
    let D := fun f : M→ℝ=>actualNativeFrameD (A.metric x) (f ∘ (A.chart x).symm) (A.chart x x)
    let dp := D (fun a=>(G.S a).p)
    let dn := D (fun a=>(G.S a).n)
    let dt := D t
    B.readIntrinsic x=switchedDivergence S (G.fE x) (G.X x) dt (D v) (D w) (G.b x) (v x) (w x)
      (G.divE x-(dot3 (G.db x) S.c+G.b x*G.divc x)/2) (Z.divergence x) ∧
    halfScalarCurvature S (G.fE x) (G.X x) (G.b x) (Z.divergence x)=R x/2 ∧
    (∀ i j,K.K x i j=K.K x j i) ∧
    K.K x 0 0+K.K x 1 1+K.K x 2 2=0 ∧ matrixSq (K.K x)=S.K₂ ∧
    dp=S.n • G.fE x-cross3 (G.X x) S.magnetic ∧
    dn=S.p • G.fE x-matrixAt (K.K x) (G.X x)-G.b x • S.magnetic-
      pRaw S.a S.j S.E₁ S.B₁-(S.n/2) • cross3 (G.X x) S.c ∧
    dt=((4/5)*S.δ) • (dn-S.σ • dp) := by
  intro B S D dp dn dt
  have rd := actual_paired_physical_switch_reads_original_book v w t vs ws ts E Z sym tr x x (A.memSource x)
    S (G.fE x) (G.X x) (G.b x) (G.threshold x) (G.electric x) (G.rotation x)
  change B.readIntrinsic x=switchedDivergence S (G.fE x) (G.X x) dt (D v) (D w) (G.b x) (v x) (w x)
    (E.divergence x) (Z.divergence x) at rd
  rw [G.electricStarDiv x] at rd
  obtain ⟨trK,dpK,dnK,dtK⟩ := K.actual_original_threshold_native_derivative_is_generated_by_the_same_two_Killing_rows x
  exact ⟨rd,G.GaussSame x,K.Ksym x,trK,K.Ksq x,dpK,dnK,dtK⟩

#print axioms ActualHorizontalPairedFirstGeometry.actual_registered_switched_divergence_reads_the_entire_native_original_paired_slot
end
end EMClassification.Tod3.SpinEnd
