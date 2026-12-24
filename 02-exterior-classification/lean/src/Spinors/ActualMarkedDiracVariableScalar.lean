import integration_tod3.SpinActualMarkedAnnihilatorNative
import integration_tod3.SpinCutoffPrice

/-! Variable real multiplication on the actual globally marked
bundle and the native physical Dirac Leibniz identity. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def sectionRealMul (F : ActualC30RMarkedSpinLift A) (c : M→ℝ)
    (s : ∀ x,F.PhysicalFiber x) (x : M) : F.PhysicalFiber x := F.sectionScale (c x) s x

def SmoothRealScalar (A : ActualSpatialMetricAtlas M) (c : M→ℝ) : Prop :=
  ∀ p,ContDiffOn ℝ ∞ (fun y=>c ((A.chart p).symm y)) (A.chart p).target

theorem writtenSection_realMul_in_target (F : ActualC30RMarkedSpinLift A)
    (c : M→ℝ) (s : ∀ x,F.PhysicalFiber x) (p : M) {y : SpaceModel} (hy : y∈(A.chart p).target) :
    F.writtenSection (F.sectionRealMul c s) p y=
      c ((A.chart p).symm y) • F.writtenSection s p y := by
  unfold writtenSection
  rw [dite_eq_left hy,dite_eq_left hy]
  let j : WrittenChart A ((A.chart p).symm y) := ⟨p,(A.chart p).map_target hy⟩
  exact F.read_sectionScale (c ((A.chart p).symm y)) s j

theorem physical_realMul_smoothed_compact_from_multiplier
    (F : ActualC30RMarkedSpinLift A) (c : M→ℝ) {s : ∀ x,F.PhysicalFiber x}
    (hc : SmoothRealScalar A c) (hs : F.SmoothSection s) (K : HasCompactSupport c) :
    F.SmoothSection (F.sectionRealMul c s) ∧ IsCompact (F.sectionSupport (F.sectionRealMul c s)) := by
  constructor
  · intro p a
    exact ((hc p).smul (hs p a)).congr (fun _ hy=>congrFun (F.writtenSection_realMul_in_target c s p hy) a)
  · apply K.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra E
    have H : c x=0 := not_ne_iff.mp (fun h=>E (subset_closure h))
    let j : WrittenChart A x := ⟨x,A.memSource x⟩
    apply hx
    apply (F.chartEquiv j).injective
    change F.read j (F.sectionScale (c x) s x)=F.read j (F.realZero x)
    rw [F.read_sectionScale,F.read_realZero,H,zero_smul]

def nativeScalarGradient (F : ActualC30RMarkedSpinLift A) (p : M)
    (c : SpaceModel→ℝ) (y : SpaceModel) : Tangent :=
  ∑ i,(fderiv ℝ c y (endUnitAxis i)) • actualMarkedFrameRow (F.coframe p y) i

theorem nativeScalarGradient_square
    (F : ActualC30RMarkedSpinLift A) (p : M) (c : SpaceModel→ℝ)
    (y : SpaceModel) (dc : DifferentiableAt ℝ c y) :
    F.nativeScalarGradient p (fun w=>c w^2) y=(2*c y) • F.nativeScalarGradient p c y := by
  have E (i : Ix3) : fderiv ℝ (fun w=>c w^2) y (endUnitAxis i)=
      (2*c y)*fderiv ℝ c y (endUnitAxis i) := by
    simp only [pow_two]
    have H : HasFDerivAt (fun w=>c w*c w) _ y := dc.hasFDerivAt.mul dc.hasFDerivAt
    rw [H.fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  simp only [nativeScalarGradient,E,Finset.smul_sum,mul_smul]

theorem actual_marked_chartDirac_realLeibniz
    (F : ActualC30RMarkedSpinLift A) (p : M) (y : SpaceModel) (c : SpaceModel→ℝ)
    (v : SpaceModel→Spin) (dc : DifferentiableAt ℝ c y)
    (dv : ∀ a,DifferentiableAt ℝ (fun w=>v w a) y) :
    F.chartDirac p (fun w=>c w • v w) y=
      c y • F.chartDirac p v y+clV (F.nativeScalarGradient p c y) (v y) := by
  let R := fun i=>actualMarkedFrameRow (F.coframe p y) i
  let C := fun i=>fderiv ℝ c y (endUnitAxis i)
  have J (i : Ix3) :
      actualNativeSpinPartial i (fun w=>c w • v w) y=
        c y • actualNativeSpinPartial i v y+C i • v y := by
    funext a
    change fderiv ℝ (fun w=>c w • v w a) y (endUnitAxis i)=
      c y • fderiv ℝ (fun w=>v w a) y (endUnitAxis i)+C i • v y a
    have H : HasFDerivAt (fun w=>c w • v w a) _ y := dc.hasFDerivAt.smul (dv a).hasFDerivAt
    rw [H.fderiv]
    simp [C,add_comm]
  have B (i : Ix3) :
      F.frameSpinCov p i (fun w=>c w • v w) y=
        c y • F.frameSpinCov p i v y+C i • v y := by
    unfold frameSpinCov
    rw [J i,smul_add]
    have lin := map_smul (actualNativeSpinLiftLinear (actualSpinSkewCoefficients (F.frameGamma p i y)))
      (c y) (v y)
    change writtenSpinConnection _ (c y • v y)=c y • writtenSpinConnection _ (v y) at lin
    rw [lin]
    abel
  have V : clV (F.nativeScalarGradient p c y) (v y)=∑ i,C i • clV (R i) (v y) := by
    change actualNativeCliffordOnVector (v y) (∑ i,C i • R i)=_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact map_smul (actualNativeCliffordOnVector (v y)) (C i) (R i)
  unfold chartDirac
  rw [V,Finset.smul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [B i]
  change actualNativeCliffordOnSpin (R i) (c y • F.frameSpinCov p i v y+C i • v y)=_
  rw [map_add,map_smul,map_smul]
  rfl

#print axioms physical_realMul_smoothed_compact_from_multiplier
#print axioms nativeScalarGradient_square
#print axioms actual_marked_chartDirac_realLeibniz
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford
