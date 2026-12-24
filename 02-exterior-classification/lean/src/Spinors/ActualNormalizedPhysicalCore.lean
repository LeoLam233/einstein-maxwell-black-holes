import integration_tod3.SpinActualMarkedNormalizedSpinor
import integration_tod3.SpinActualGrowingCorePairedRigidity
import integration_tod3.SpinActualNativeNormalizedH1Slots

/-! Normalization by the mass of the one physical connected core.
The same q and same scalar factor are used in every actual chart.
No a priori bound on the original growing spinor is introduced. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinRegularization
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def actualGrowingCoreAmplitude (F : ActualC30RMarkedSpinLift A)
    (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x) : M→ℝ :=
  F.markedPhysicalSpinNorm (F.markedPhysicalNormalizedSpinor τ ψ)

variable [MeasurableSpace M]

def actualGrowingCoreUnscaledL2 (F : ActualC30RMarkedSpinLift A)
    (μ : Measure M) (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x) : ℝ :=
  actualScalarL2Size μ (F.actualGrowingCoreAmplitude τ ψ)

def actualGrowingCoreRescale (F : ActualC30RMarkedSpinLift A)
    (μ : Measure M) (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x) : ℝ :=
  (1+F.actualGrowingCoreUnscaledL2 μ τ ψ)⁻¹

def actualGrowingCoreUnitSpinor (F : ActualC30RMarkedSpinLift A)
    (μ : Measure M) (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x) : ∀ x,F.PhysicalFiber x :=
  F.sectionRealMul (fun _=>F.actualGrowingCoreRescale μ τ ψ) (F.markedPhysicalNormalizedSpinor τ ψ)

omit [MeasurableSpace M] in
theorem actual_marked_physical_spin_norm_mul_real
    (F : ActualC30RMarkedSpinLift A) (b : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x) (x : M) :
    F.markedPhysicalSpinNorm (F.sectionRealMul b ψ) x=|b x| *F.markedPhysicalSpinNorm ψ x := by
  let p : WrittenChart A x := ⟨x,A.memSource x⟩
  have T : F.squaredNorm (F.sectionRealMul b ψ x)=(b x)^2*F.squaredNorm (ψ x) := by
    change F.squaredNorm (F.sectionScale (b x) ψ x)=_
    rw [F.squaredNorm_same_true_frame p,F.read_sectionScale,actual_true_sqSpin_real_mul,
      ←F.squaredNorm_same_true_frame p (ψ x)]
  unfold markedPhysicalSpinNorm
  rw [T,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem actual_growing_core_rescale_positive_le_one
    (F : ActualC30RMarkedSpinLift A) (μ : Measure M) (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x) :
    F.actualGrowingCoreRescale μ τ ψ∈Ioc (0:ℝ) 1 := by
  have H : 0≤F.actualGrowingCoreUnscaledL2 μ τ ψ := Real.sqrt_nonneg _
  have Pos : 0<1+F.actualGrowingCoreUnscaledL2 μ τ ψ := by linarith
  exact ⟨inv_pos.mpr Pos,inv_le_one_of_one_le₀ (by linarith)⟩

theorem actual_growing_same_physical_normalized_mass_on_whole_core
    (F : ActualC30RMarkedSpinLift A) (μ : Measure M) (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x) :
    let x := F.actualGrowingCoreUnscaledL2 μ τ ψ
    let q := F.actualGrowingCoreUnitSpinor μ τ ψ
    actualScalarL2Size μ (F.markedPhysicalSpinNorm q)=x/(1+x) ∧
    (∫ y,F.squaredNorm (q y) ∂μ)≤1 := by
  intro x q
  have b := F.actual_growing_core_rescale_positive_le_one μ τ ψ
  have amp : F.markedPhysicalSpinNorm q=(fun y=>F.actualGrowingCoreAmplitude τ ψ y/(1+x)) := by
    funext y
    change F.markedPhysicalSpinNorm (F.sectionRealMul (fun _=>F.actualGrowingCoreRescale μ τ ψ)
      (F.markedPhysicalNormalizedSpinor τ ψ)) y=_
    rw [F.actual_marked_physical_spin_norm_mul_real,abs_of_pos b.1]
    change (1+x)⁻¹*F.actualGrowingCoreAmplitude τ ψ y=
      F.actualGrowingCoreAmplitude τ ψ y/(1+x)
    rw [div_eq_mul_inv,mul_comm]
  have x₀ : 0≤x := Real.sqrt_nonneg _
  have S : actualScalarL2Size μ (F.markedPhysicalSpinNorm q)=x/(1+x) := by
    rw [amp,actual_scalar_L2Size_div μ _ (by linarith : 0<1+x)]
    rfl
  have eq : (fun y=>(F.markedPhysicalSpinNorm q y)^2)=(fun y=>F.squaredNorm (q y)) := by
    funext y
    exact Real.sq_sqrt (F.actual_marked_squaredNorm_nonnegative (q y))
  have P : 0≤∫ y,F.squaredNorm (q y) ∂μ :=
    integral_nonneg (fun y=>F.actual_marked_squaredNorm_nonnegative (q y))
  have L : x/(1+x)≤1 := (div_le_one (by linarith : 0<1+x)).2 (by linarith)
  have l : 0≤x/(1+x) := div_nonneg x₀ (by linarith)
  have sq : (x/(1+x))^2≤1 := by nlinarith only [mul_nonneg l (sub_nonneg.mpr L),L]
  have I : ∫ y,F.squaredNorm (q y) ∂μ=(x/(1+x))^2 := by
    rw [←S,actualScalarL2Size,eq,Real.sq_sqrt P]
  exact ⟨S,I.trans_le sq⟩

theorem actual_growing_same_chart_core_normalized_test_smooth
    (F : ActualC30RMarkedSpinLift A) (μ : Measure M) (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x)
    (τS : SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x) (Ψ : F.SmoothSection ψ) :
    F.SmoothSection (F.actualGrowingCoreUnitSpinor μ τ ψ) := by
  intro p a
  have G := F.actual_marked_normalized_spinor_smooth τ ψ τS τ₀ Ψ p a
  have C : ContDiffOn ℝ ∞ (fun _ : SpaceModel=>F.actualGrowingCoreRescale μ τ ψ)
      (A.chart p).target := contDiffOn_const
  refine (C.smul G).congr (fun y hy=>?_ )
  exact congrFun (F.writtenSection_realMul_in_target (fun _=>F.actualGrowingCoreRescale μ τ ψ)
    (F.markedPhysicalNormalizedSpinor τ ψ) p hy) a

theorem actual_growing_unit_spinor_true_native_marked_read
    (F : ActualC30RMarkedSpinLift A) (μ : Measure M) (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x)
    (p : M) (y : SpaceModel) (hy : y∈(A.chart p).target)
    (L : NativeSpinQuaternion) (L₁ : nativeSpinQNorm L=1) :
    let z := nativeSpinQAction L (F.writtenSection ψ p y)
    let t := τ ((A.chart p).symm y)
    nativeSpinQAction L (F.writtenSection (F.actualGrowingCoreUnitSpinor μ τ ψ) p y)=
      F.actualGrowingCoreRescale μ τ ψ • normalizedSpin (f (sqSpin z) t) z := by
  intro z t
  let Q := actualNativeQuaternionActionLinear L
  rw [actualGrowingCoreUnitSpinor,F.writtenSection_realMul_in_target _ _ p hy,
    markedPhysicalNormalizedSpinor,F.writtenSection_realMul_in_target _ _ p hy]
  change Q (F.actualGrowingCoreRescale μ τ ψ •
    ((F.markedPhysicalSpinRegularizer τ ψ ((A.chart p).symm y))⁻¹ • F.writtenSection ψ p y))=_
  rw [map_smul,map_smul]
  have R : F.markedPhysicalSpinRegularizer τ ψ ((A.chart p).symm y)=f (sqSpin z) t := by
    unfold markedPhysicalSpinRegularizer
    change f (F.squaredNorm (ψ ((A.chart p).symm y))) t=
      f (sqSpin (nativeSpinQAction L (F.writtenSection ψ p y))) t
    rw [F.squaredNorm_writtenSection ψ p y hy,actual_c30r_spin_quaternion_norm,L₁,one_mul]
  rw [R]
  congr 1
  funext i
  simp only [normalizedSpin,one_div,Pi.smul_apply,smul_eq_mul,Complex.real_smul]
  rfl

#print axioms actual_growing_same_physical_normalized_mass_on_whole_core
#print axioms actual_growing_same_chart_core_normalized_test_smooth
#print axioms actual_growing_unit_spinor_true_native_marked_read
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford
