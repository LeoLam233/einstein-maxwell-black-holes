import integration_tod3.SpinActualMarkedDiracVariableScalar
import integration_tod3.SpinActualMarkedPhysicalNormIntegral

/-! The manuscript's L5035–40 compact cutoff and its price
are for the very same global bundle Dirac and true metric. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinRegularization
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10500000

theorem actual_true_sqSpin_real_mul (c : ℝ) (z : Spin) :
    sqSpin (c • z)=c^2*sqSpin z := by
  have E : c • z=(c:ℂ) • z := by
    funext i
    simp only [Pi.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [E]
  spin_components

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def actualOwnScalarGradient (F : ActualC30RMarkedSpinLift A) (χ : M→ℝ) (x : M) : Tangent :=
  F.nativeScalarGradient x (fun y=>χ ((A.chart x).symm y)) (A.chart x x)

def actualSquaredCutoffTest (F : ActualC30RMarkedSpinLift A) (χ : M→ℝ)
    (ξ : ∀ x,F.PhysicalFiber x) : ∀ x,F.PhysicalFiber x :=
  F.sectionRealMul (fun x=>χ x^2) ξ

theorem actual_squaredCutoffTest_smooth_compact
    (F : ActualC30RMarkedSpinLift A) (χ : M→ℝ) (ξ : ∀ x,F.PhysicalFiber x)
    (χs : SmoothRealScalar A χ) (χk : HasCompactSupport χ) (ξs : F.SmoothSection ξ) :
    F.SmoothSection (F.actualSquaredCutoffTest χ ξ) ∧
      IsCompact (F.sectionSupport (F.actualSquaredCutoffTest χ ξ)) := by
  apply F.physical_realMul_smoothed_compact_from_multiplier _ (fun p=>(χs p).pow 2) ξs
  apply χk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closure
  intro x hx
  exact subset_closure (show χ x≠0 from fun h=>hx (by simp [h]))

theorem actual_squaredCutoffTest_fibre_norm
    (F : ActualC30RMarkedSpinLift A) (χ : M→ℝ) (ξ : ∀ x,F.PhysicalFiber x) (x : M) :
    F.squaredNorm (F.actualSquaredCutoffTest χ ξ x)=χ x^4*F.squaredNorm (ξ x) := by
  let q : WrittenChart A x := ⟨x,A.memSource x⟩
  rw [F.squaredNorm_same_true_frame q,F.squaredNorm_same_true_frame q (ξ x)]
  change sqSpin (F.read q (F.sectionScale (χ x^2) ξ x))=_
  rw [F.read_sectionScale,actual_true_sqSpin_real_mul]
  ring

theorem actual_squaredCutoffTest_dirac_price_of_same_null
    (F : ActualC30RMarkedSpinLift A) (χ : M→ℝ) (ξ : ∀ x,F.PhysicalFiber x)
    (χs : SmoothRealScalar A χ) (ξs : F.SmoothSection ξ)
    (null : F.physicalDirac ξ=F.realZero) (x : M) (τ : ℝ) (τ₀ : 0<τ) :
    F.squaredNorm (F.physicalDirac (F.actualSquaredCutoffTest χ ξ) x)/
      (f (F.squaredNorm (F.actualSquaredCutoffTest χ ξ x)) τ)^2≤
      4*dot (F.actualOwnScalarGradient χ x) (F.actualOwnScalarGradient χ x)*Real.sqrt (F.squaredNorm (ξ x)) := by
  let e := A.chart x
  let y := e x
  let j : WrittenChart A x := ⟨x,A.memSource x⟩
  let v := F.writtenSection ξ x
  let c := fun w=>χ (e.symm w)
  let d := F.nativeScalarGradient x c y
  have yT : y∈e.target := e.map_source (A.memSource x)
  have atx : c y=χ x := by
    change χ (e.symm (e x))=χ x
    rw [e.left_inv (A.memSource x)]
  have read : v y=F.read j (ξ x) := F.writtenSection_at_actual_point ξ (A.memSource x)
  have cv : F.chartDirac x v y=0 := by
    have Z := congrArg (fun U=>F.read j (U x)) null
    change F.read j (F.write j (F.chartDirac x v y))=F.read j (F.realZero x) at Z
    rwa [F.read_write_in_own_chart,F.read_realZero] at Z
  have dc : DifferentiableAt ℝ c y :=
    (((χs x) y yT).contDiffAt (e.open_target.mem_nhds yT)).differentiableAt (by simp)
  have dv := F.smooth_is_C1 ξs x y yT
  have Eq : F.writtenSection (F.actualSquaredCutoffTest χ ξ) x=ᶠ[𝓝 y](fun w=>c w^2 • v w) :=
    (e.open_target.eventually_mem yT).mono (fun _ h=>F.writtenSection_realMul_in_target (fun x=>χ x^2) ξ x h)
  have Id : F.chartDirac x (F.writtenSection (F.actualSquaredCutoffTest χ ξ) x) y=
      (2*χ x) • clV d (v y) := by
    rw [F.actual_marked_chartDirac_function_germ x Eq,
      F.actual_marked_chartDirac_realLeibniz x y (fun w=>c w^2) v (dc.pow 2) dv,cv,smul_zero,zero_add,
      F.nativeScalarGradient_square x c y dc,atx]
    exact map_smul (actualNativeCliffordOnVector (v y)) (2*χ x) d
  have W : F.read j (F.physicalDirac (F.actualSquaredCutoffTest χ ξ) x)=
      ((2*χ x:ℝ):ℂ) • clV d (v y) := by
    change F.read j (F.write j (F.chartDirac x (F.writtenSection (F.actualSquaredCutoffTest χ ξ) x) y))=_
    rw [F.read_write_in_own_chart,Id]
    funext a
    simp [Pi.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [F.actual_squaredCutoffTest_fibre_norm χ ξ x,
    F.squaredNorm_same_true_frame j (F.physicalDirac (F.actualSquaredCutoffTest χ ξ) x),W,
    F.squaredNorm_same_true_frame j (ξ x),←read]
  exact cutoff_spin_point_price (χ x) τ τ₀ d (v y)

#print axioms actual_squaredCutoffTest_smooth_compact
#print axioms actual_squaredCutoffTest_fibre_norm
#print axioms actual_squaredCutoffTest_dirac_price_of_same_null
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford
