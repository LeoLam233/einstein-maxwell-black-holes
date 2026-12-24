import integration_tod3.PairedFluxActualPhysicalBulkPrices
import integration_tod3.SpinActualPhysicalScalarTransportResidual
import integration_tod3.SpinActualSamePhysicalCutoffBook

/-! The original paired geometric coercivity and the marked spin
identity pay the actual global physical transport square. This is
the same source/current/bulk consumed by the compact and growing
exhaustions; no separately estimated transport field is introduced. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 RestHarmonic SpinClifford SpinRegularization PairedGeometry
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_paired_physical_book_pays_same_transport_and_geometry
    (F G : ActualC30RMarkedSpinLift A) (R t τ υ : M→ℝ)
    (ψ : ∀ x,F.PhysicalFiber x) (ζ : ∀ x,G.PhysicalFiber x)
    (τS : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x)
    (υS : ActualC30RMarkedSpinLift.SmoothRealScalar A υ) (υ₀ : ∀ x,0<υ x)
    (Ψ : F.SmoothSection ψ) (Z : G.SmoothSection ζ)
    (ts : restActualSpatialWrittenSmooth A t)
    (EStarField ZField : RestActualSpatialDivergenceField A)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (p x : M) (px : x∈(A.chart p).source)
    (σ ς : ℝ) (hσ : σ=1 ∨ σ= -1) (hς : ς=1 ∨ ς= -1)
    (mark : F.coframe p=ᶠ[𝓝 (A.chart p x)](fun y=>actualPhysicalOrientedSpinCoframe σ (A.metric p y)))
    (mark' : G.coframe p=ᶠ[𝓝 (A.chart p x)](fun y=>actualPhysicalOrientedSpinCoframe ς (A.metric p y)))
    (Rsame : R x=actualNativeFullScalarCurvature (A.metric p) (A.chart p x))
    (S : ActualPairSlot) (e X dp dn db : V3) (b divE divc : ℝ) (K : M3)
    (teq : t x=S.t)
    (eeq : (fun i=>EStarField.vector p (A.chart p x) i)=
      (actualSpinFrame (A.metric p (A.chart p x))).mulVec (EStar S e b))
    (Zeq : (fun i=>ZField.vector p (A.chart p x) i)=
      (actualSpinFrame (A.metric p (A.chart p x))).mulVec (cross3 X S.c))
    (srcMix : sq3 X+b^2=S.W₀)
    (dbEq : db=(-S.n) • S.magnetic-cross3 X e)
    (divEq : divE=dot3 S.c db) (cEq : divc=0)
    (divStar : EStarField.divergence x=divE-(dot3 db S.c+b*divc)/2)
    (gauss : halfScalarCurvature S e X b (ZField.divergence x)=R x/2)
    (Ksym : ∀ i j,K i j=K j i) (Ktr : K 0 0+K 1 1+K 2 2=0)
    (KE : matrixSq K=S.K₂)
    (dpEq : dp=S.n • e-cross3 X S.magnetic)
    (dnEq : dn=S.p • e-matrixAt K X-b • S.magnetic-pRaw S.a S.j S.E₁ S.B₁-
      (S.n/2) • cross3 X S.c)
    (dtEq : actualNativeFrameD (A.metric p) (t ∘ (A.chart p).symm) (A.chart p x)=
      (4/5*S.δ) • (dn-S.σ • dp)) :
    let v := F.markedPhysicalSpinRegularizer τ ψ
    let w := G.markedPhysicalSpinRegularizer υ ζ
    let vs := (F.actual_marked_positive_regularizer_written_smooth τ ψ τS τ₀ Ψ).1
    let ws := (G.actual_marked_positive_regularizer_written_smooth υ ζ υS υ₀ Z).1
    let J := F.markedSpinEnergyDivergenceField τ ψ τS τ₀ Ψ smooth sym
    let L := G.markedSpinEnergyDivergenceField υ ζ υS υ₀ Z smooth sym
    let W := actualPairedWrittenPhysicalSwitch v w t vs ws ts EStarField ZField sym tr
    let src := fun y=>F.markedSameSpinBookSource τ R ψ y+G.markedSameSpinBookSource υ R ζ y
    let bulk := actualPhysicalPairedBulk W J L src x
    let r := actualPhysicalTransportSquare v EStarField ZField x
    0≤r ∧ r≤150*bulk ∧
      ((v x)^2+(w x)^2)*defectQuadratic S≤(195*commonDefectWeight S)*bulk := by
  intro v w vs ws J L W src bulk r
  let h := A.metric p
  let y := A.chart p x
  let D := fun q : M→ℝ=>actualNativeFrameD h (q ∘ (A.chart p).symm) y
  have yt : y∈(A.chart p).target := (A.chart p).map_source px
  have sy : ∀ i j,h y i j=h y j i :=
    fun i j=>congrFun (congrFun (sym p y yt) j) i
  have rr : r=scalarGradError (v x) (D v) (EPlus S e X b) := by
    have N := actual_physicalTransportSquare_from_native_frame v vs EStarField ZField p x px sy (pos p y yt)
    change r=sq3 ((2:ℝ) • D v-v x • actualPhysicalTransportNativeEPlus EStarField ZField p y) at N
    rw [actual_physicalTransportNativeEPlus_reads_same_book_slot EStarField ZField p y S b e X sy (pos p y yt) eeq Zeq] at N
    exact N
  have O := actual_paired_same_two_physical_spin_books_subtract F G R t τ υ ψ ζ τS τ₀ υS υ₀ Ψ Z ts
    EStarField ZField sym pos tr smooth p x px σ ς hσ hς mark mark' S e X db b divE divc teq eeq Zeq
    srcMix dbEq divEq cEq divStar gauss
  let Q := Ractual S e X (D t) b (v x) (w x) (D v) (D w)
  change bulk=Q+(F.markedSameSpinBookCost τ R ψ J x+G.markedSameSpinBookCost υ R ζ L x) at O
  have Fcost : 0≤F.markedSameSpinBookCost τ R ψ J x := by
    rw [F.actual_marked_same_physical_open_chart_energy_cost τ R ψ τS τ₀ Ψ smooth sym pos p x px σ hσ mark Rsame]
    exact actual_native_Clifford_cost_nonnegative _ _ _ _
  have Gcost : 0≤G.markedSameSpinBookCost υ R ζ L x := by
    rw [G.actual_marked_same_physical_open_chart_energy_cost υ R ζ υS υ₀ Z smooth sym pos p x px ς hς mark' Rsame]
    exact actual_native_Clifford_cost_nonnegative _ _ _ _
  have qb : Q≤bulk := by linarith only [O,Fcost,Gcost]
  have vp : 0<v x := source_f_positive (F.actual_marked_squaredNorm_nonnegative (ψ x)) (τ₀ x)
  have P : 0<(v x)^2+(w x)^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos vp) (sq_nonneg _)
  obtain ⟨_,T,Kp⟩ := actual_paired_physical_pointwise_prices S K X e dp dn (D t) (D v) (D w)
    b (v x) (w x) Ksym Ktr KE srcMix dpEq dnEq dtEq P
  have t1 := (actual_physical_slot_threshold_below_one S).2.trans (by norm_num : (4:ℝ)/5≤1)
  have cw : 0≤commonDefectWeight S :=
    (add_pos (exact_H_defect_coercivity S le_rfl t1).1 (exact_H_defect_coercivity S t1 le_rfl).1).le
  have rr0 : 0≤r := by rw [rr]; exact norm_sq3_nonneg _
  exact ⟨rr0,rr.le.trans (T.trans (mul_le_mul_of_nonneg_left qb (by norm_num))),
    Kp.trans (mul_le_mul_of_nonneg_left qb (mul_nonneg (by norm_num) cw))⟩

#print axioms actual_paired_physical_book_pays_same_transport_and_geometry
end
end EMClassification.Tod3.SwitchedFlux