import integration_tod3.SpinActualPairedPhysicalTransportPrice

/-! C30R's no-reflection case really uses w=0, not a fictitious
second positive regularized spinor. Only H(1) enters its coercive
book, and the nonexistent spin current is identically zero. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 RestHarmonic SpinClifford SpinRegularization PairedGeometry
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def actualZeroSpatialDivergenceField (A : ActualSpatialMetricAtlas M) :
    RestActualSpatialDivergenceField A where
  vector := fun _ _=>0
  smooth := fun _=>contDiffOn_const
  changes := by intro _ _ _ _; exact map_zero _
  divergence := fun _=>0
  divContinuous := continuous_const
  actual_div := by
    intro p y hy
    simp [normCutSpatialPartial]

theorem actual_one_sided_native_scalar_defect_first
    (S : ActualPairSlot) (e X dv dt : V3) (b v : ℝ) (v₀ : 0<v) :
    Ractual S e X dt b v 0 dv 0=scalarGradError v dv (EPlus S e X b)+v^2*S.H 1 := by
  have t1 := (actual_physical_slot_threshold_below_one S).2.trans (by norm_num : (4:ℝ)/5≤1)
  have H : S.t*v^2≤v^2 := mul_le_of_le_one_left (sq_nonneg _) t1
  unfold Ractual
  simp only [zero_pow (show (2:ℕ)≠0 by decide),add_zero,sub_zero,ite_eq_left H,
    div_self (pow_ne_zero _ v₀.ne')]
  simp [scalarGradError,sq3,dot3]

theorem actual_one_sided_physical_book_pays_original_transport
    (F : ActualC30RMarkedSpinLift A) (R t τ : M→ℝ)
    (ψ : ∀ x,F.PhysicalFiber x)
    (τS : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x)
    (Ψ : F.SmoothSection ψ) (ts : restActualSpatialWrittenSmooth A t)
    (EStarField ZField : RestActualSpatialDivergenceField A)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (p x : M) (px : x∈(A.chart p).source) (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (mark : F.coframe p=ᶠ[𝓝 (A.chart p x)](fun y=>actualPhysicalOrientedSpinCoframe σ (A.metric p y)))
    (Rsame : R x=actualNativeFullScalarCurvature (A.metric p) (A.chart p x))
    (S : ActualPairSlot) (e X db : V3) (b divE divc : ℝ) (teq : t x=S.t)
    (eeq : (EStarField.vector p (A.chart p x)).ofLp=
      (actualSpinFrame (A.metric p (A.chart p x))).mulVec (EStar S e b))
    (Zeq : (ZField.vector p (A.chart p x)).ofLp=
      (actualSpinFrame (A.metric p (A.chart p x))).mulVec (cross3 X S.c))
    (srcMix : sq3 X+b^2=S.W₀) (dbEq : db=(-S.n) • S.magnetic-cross3 X e)
    (divEq : divE=dot3 S.c db) (cEq : divc=0)
    (divStar : EStarField.divergence x=divE-(dot3 db S.c+b*divc)/2)
    (gauss : halfScalarCurvature S e X b (ZField.divergence x)=R x/2) :
    let v := F.markedPhysicalSpinRegularizer τ ψ
    let vs := (F.actual_marked_positive_regularizer_written_smooth τ ψ τS τ₀ Ψ).1
    let J := F.markedSpinEnergyDivergenceField τ ψ τS τ₀ Ψ smooth sym
    let L := actualZeroSpatialDivergenceField A
    let W := actualPairedWrittenPhysicalSwitch v (fun _=>0) t vs (fun _=>contDiffOn_const) ts
      EStarField ZField sym tr
    let src := F.markedSameSpinBookSource τ R ψ
    let bulk := actualPhysicalPairedBulk W J L src x
    let r := actualPhysicalTransportSquare v EStarField ZField x
    0≤r ∧ r≤bulk ∧ (v x)^2*defectQuadratic S≤defectWeight S 1*bulk := by
  intro v vs J L W src bulk r
  let y := A.chart p x
  let D := fun q : M→ℝ=>actualNativeFrameD (A.metric p) (q ∘ (A.chart p).symm) y
  have yt : y∈(A.chart p).target := (A.chart p).map_source px
  have sy : ∀ y∈(A.chart p).target,∀ i j,A.metric p y i j=A.metric p y j i :=
    fun a ha i j=>congrFun (congrFun (sym p a ha) j) i
  have zD : D (fun _=>0)=0 := by
    unfold D actualNativeFrameD actualNativeFrameCovector normCutSpatialPartial
    change (actualSpinFrame (A.metric p y)).transpose.mulVec
      (fun i=>fderiv ℝ (fun _ : SpaceModel=>(0:ℝ)) y (endUnitAxis i))=0
    have H : (fun i=>fderiv ℝ (fun _ : SpaceModel=>(0:ℝ)) y (endUnitAxis i))=(0:V3) := by
      funext i
      simp
    rw [H,Matrix.mulVec_zero]
  have rr : r=scalarGradError (v x) (D v) (EPlus S e X b) := by
    have N := actual_physicalTransportSquare_from_native_frame v vs EStarField ZField p x px (sy y yt) (pos p y yt)
    change r=sq3 ((2:ℝ) • D v-v x • actualPhysicalTransportNativeEPlus EStarField ZField p y) at N
    rw [actual_physicalTransportNativeEPlus_reads_same_book_slot EStarField ZField p y S b e X
      (sy y yt) (pos p y yt) eeq Zeq] at N
    exact N
  have v0 : 0<v x := source_f_positive (F.actual_marked_squaredNorm_nonnegative (ψ x)) (τ₀ x)
  have Wr := actual_paired_physical_switch_reads_original_book v (fun _=>0) t vs (fun _=>contDiffOn_const)
    ts EStarField ZField sym tr p x px S e X b teq eeq Zeq
  change W.readIntrinsic x=switchedDivergence S e X (D t) (D v) (D (fun _=>0))
    b (v x) 0 (EStarField.divergence x) (ZField.divergence x) at Wr
  rw [zD] at Wr
  have posv : 0<(v x)^2+(0:ℝ)^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos v0) (sq_nonneg _)
  have SId := actual_scalar_local_identity S e X db (D t) (D v) 0 b (v x) 0
    divE divc (ZField.divergence x) posv srcMix dbEq divEq cEq
  dsimp only at SId
  rw [←divStar,←Wr,gauss,actual_one_sided_native_scalar_defect_first S e X (D v) (D t) b (v x) v0,
    ←rr] at SId
  have Va := actual_marked_written_gradient_square_on_same_chart F v vs p x px σ hσ (sy) (pos p) mark
  have CA := F.actual_marked_same_physical_open_chart_energy_cost τ R ψ τS τ₀ Ψ smooth sym pos p x px σ hσ mark Rsame
  change F.markedSameSpinBookCost τ R ψ J x=_ at CA
  have cost0 : 0≤F.markedSameSpinBookCost τ R ψ J x := by
    rw [CA]
    exact actual_native_Clifford_cost_nonnegative _ _ _ _
  change dot (F.actualOwnScalarGradient v x) (F.actualOwnScalarGradient v x)=sq3 (D v) at Va
  have book : bulk=r+(v x)^2*S.H 1+F.markedSameSpinBookCost τ R ψ J x := by
    change src x+(J.divergence x+0)-W.readIntrinsic x=_
    unfold ActualC30RMarkedSpinLift.markedSameSpinBookCost
    change src x+(J.divergence x+0)-W.readIntrinsic x=
      r+(v x)^2*S.H 1+(src x+J.divergence x-
       (4*dot (F.actualOwnScalarGradient v x) (F.actualOwnScalarGradient v x)+R x/2*(v x)^2))
    rw [Va]
    simp only [zero_pow (show (2:ℕ)≠0 by decide),add_zero,sq3,dot3,Pi.zero_apply,mul_zero] at SId
    simp only [sq3,dot3]
    linear_combination SId
  have t1 := (actual_physical_slot_threshold_below_one S).2.trans (by norm_num : (4:ℝ)/5≤1)
  have H0 := original_H_nonneg S t1 le_rfl
  obtain ⟨D0,D1⟩ := exact_H_defect_coercivity S t1 le_rfl
  have r0 : 0≤r := by rw [rr]; exact norm_sq3_nonneg _
  have Q : (v x)^2*S.H 1≤bulk := by linarith only [book,r0,cost0]
  have Q' : (v x)^2*defectQuadratic S≤defectWeight S 1*((v x)^2*S.H 1) := by
    calc
      _≤(v x)^2*(defectWeight S 1*S.H 1) := mul_le_mul_of_nonneg_left D1 (sq_nonneg _)
      _=_ := by ring
  exact ⟨r0,by linarith only [book,cost0,mul_nonneg (sq_nonneg (v x)) H0],
    Q'.trans (mul_le_mul_of_nonneg_left Q D0.le)⟩

#print axioms actual_one_sided_native_scalar_defect_first
#print axioms actual_one_sided_physical_book_pays_original_transport
end
end EMClassification.Tod3.SwitchedFlux