import integration_tod3.SpinActualFoldedDoubleConnectionPrices

/-! Evaluate the two orders without changing which side contains the Maxwell
divergence. One physical spinor and its genuine reflected value contribute the
two Clifford costs in both orders. The scalar remainder selects the transport
price of whichever of those two slots is first, in the original physical frame. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic SwitchedFlux PairedGeometry SpinRegularization
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10800000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_genuine_folded_original_Maxwell_bulk_controls_the_selected_spin_transport_and_both_Clifford_costs
    (F : ActualC30RMarkedSpinLift A) (τ R d : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x)
    (τS : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x) (Ψ : F.SmoothSection ψ)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (p q x z : M) (px : x∈(A.chart p).source) (qz : z∈(A.chart q).source)
    (σ ς : ℝ) (hσ : σ=1 ∨ σ= -1) (hς : ς=1 ∨ ς= -1)
    (mark : F.coframe p=ᶠ[𝓝 (A.chart p x)](fun y=>actualPhysicalOrientedSpinCoframe σ (A.metric p y)))
    (mark' : F.coframe q=ᶠ[𝓝 (A.chart q z)](fun y=>actualPhysicalOrientedSpinCoframe ς (A.metric q y)))
    (Rx : R x=actualNativeFullScalarCurvature (A.metric p) (A.chart p x))
    (Rz : R z=actualNativeFullScalarCurvature (A.metric q) (A.chart q z))
    (Risom : R z=R x) (zero : d z=0)
    (S : ActualPairSlot) (K : M3) (X E dp dn db dt dv dw : V3) (b divE divc divZ : ℝ)
    (mix : sq3 X+b^2=S.W₀) (db_eq : db=(-S.n) • S.magnetic-cross3 X E)
    (dE : divE=dot3 S.c db) (dc : divc=0)
    (gauss : halfScalarCurvature S E X b divZ=R x/2)
    (Ksym : ∀ i j,K i j=K j i) (Ktr : K 0 0+K 1 1+K 2 2=0)
    (KE : matrixSq K=S.K₂)
    (dpEq : dp=S.n • E-cross3 X S.magnetic)
    (dnEq : dn=S.p • E-matrixAt K X-b • S.magnetic-pRaw S.a S.j S.E₁ S.B₁-
      (S.n/2) • cross3 X S.c)
    (dtEq : dt=(4/5*S.δ) • (dn-S.σ • dp))
    (grad :
      let f := F.markedPhysicalSpinRegularizer τ ψ
      dot (F.actualOwnScalarGradient f x) (F.actualOwnScalarGradient f x)=sq3 dv ∧
      dot (F.actualOwnScalarGradient f z) (F.actualOwnScalarGradient f z)=sq3 dw)
    (order : Bool) :
    let f := F.markedPhysicalSpinRegularizer τ ψ
    let a := if order then f z else f x
    let b₁ := if order then f x else f z
    let da := if order then dw else dv
    let db₁ := if order then dv else dw
    let J := F.markedSpinEnergyDivergenceField τ ψ τS τ₀ Ψ smooth sym
    let src := F.markedSameSpinBookSource τ R ψ
    let P := actualDoubleSwitchedBulk d J src x+actualDoubleSwitchedBulk d J src z
    d x=switchedDivergence S E X dt da db₁ b a b₁ (divE-(dot3 db S.c+b*divc)/2) divZ →
    0≤P ∧ F.markedSameSpinBookCost τ R ψ J x≤P ∧
      F.markedSameSpinBookCost τ R ψ J z≤P ∧
      scalarGradError a da (EPlus S E X b)≤150*P ∧
      ((f x)^2+(f z)^2)*defectQuadratic S≤(195*commonDefectWeight S)*P := by
  intro f a b₁ da db₁ J src P dread
  let C := fun y=>F.markedSameSpinBookCost τ R ψ J y
  let Q := Ractual S E X dt b a b₁ da db₁
  have readf (y : M) : 0<f y :=
    source_f_positive (F.actual_marked_squaredNorm_nonnegative (ψ y)) (τ₀ y)
  have W : a^2+b₁^2=(f x)^2+(f z)^2 := by
    cases order <;> simp only [a,b₁,Bool.false_eq_true,ite_false,ite_true,add_comm]
  have G : sq3 da+sq3 db₁=sq3 dv+sq3 dw := by
    cases order <;> simp only [da,db₁,Bool.false_eq_true,ite_false,ite_true,add_comm]
  have w0 : 0<a^2+b₁^2 := by
    rw [W]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (readf x)) (sq_nonneg _)
  have Hx : 0≤C x := by
    change 0≤F.markedSameSpinBookCost τ R ψ J x
    rw [F.actual_marked_same_physical_open_chart_energy_cost τ R ψ τS τ₀ Ψ smooth sym pos p x px σ hσ mark Rx]
    exact actual_native_Clifford_cost_nonnegative _ _ _ _
  have Hz : 0≤C z := by
    change 0≤F.markedSameSpinBookCost τ R ψ J z
    rw [F.actual_marked_same_physical_open_chart_energy_cost τ R ψ τS τ₀ Ψ smooth sym pos q z qz ς hς mark' Rz]
    exact actual_native_Clifford_cost_nonnegative _ _ _ _
  have sc := actual_scalar_local_identity S E X db dt da db₁ b a b₁ divE divc divZ w0 mix db_eq dE dc
  change 4*(sq3 da+sq3 db₁)+halfScalarCurvature S E X b divZ*(a^2+b₁^2)=
    switchedDivergence S E X dt da db₁ b a b₁ (divE-(dot3 db S.c+b*divc)/2) divZ+Q at sc
  rw [gauss,←dread,W,G] at sc
  have cx : C x=src x+J.divergence x-(4*sq3 dv+R x/2*(f x)^2) := by
    change src x+J.divergence x-
      (4*dot (F.actualOwnScalarGradient f x) (F.actualOwnScalarGradient f x)+R x/2*(f x)^2)=_
    rw [grad.1]
  have cz : C z=src z+J.divergence z-(4*sq3 dw+R x/2*(f z)^2) := by
    change src z+J.divergence z-
      (4*dot (F.actualOwnScalarGradient f z) (F.actualOwnScalarGradient f z)+R z/2*(f z)^2)=_
    rw [grad.2,Risom]
  have eq : P=Q+C x+C z := by
    unfold P actualDoubleSwitchedBulk
    rw [zero]
    linarith only [cx,cz,sc]
  have le : Q≤P := by linarith only [eq,Hx,Hz]
  obtain ⟨q0,rp,qp⟩ := actual_paired_physical_pointwise_prices S K X E dp dn dt da db₁ b a b₁
    Ksym Ktr KE mix dpEq dnEq dtEq w0
  rw [W] at qp
  have t1 := (actual_physical_slot_threshold_below_one S).2.trans (by norm_num : (4:ℝ)/5≤1)
  have c0 : 0≤commonDefectWeight S :=
    (add_pos (exact_H_defect_coercivity S le_rfl t1).1 (exact_H_defect_coercivity S t1 le_rfl).1).le
  have Xle : C x≤P := by linarith only [q0,Hz,eq]
  have Zle : C z≤P := by linarith only [q0,Hx,eq]
  exact ⟨q0.trans le,Xle,Zle,rp.trans (mul_le_mul_of_nonneg_left le (by norm_num)),
    qp.trans (mul_le_mul_of_nonneg_left le (mul_nonneg (by norm_num) c0))⟩

#print axioms actual_genuine_folded_original_Maxwell_bulk_controls_the_selected_spin_transport_and_both_Clifford_costs
end
end EMClassification.Tod3.SpinEnd
