import integration_tod3.SpinActualMarkedHilbertFrames
import integration_tod3.SpinActualMarkedDiracContraction

/-! The genuine Spin(3) transition between two physical charts
is a real Euclidean isometry on the four scalar components.
This is the transition used to glue strong cube limits; the
sup norm on a complex product is not used as a spin norm. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4
open scoped Topology ContDiff BigOperators Matrix InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10500000

def actualSpinHilbertLinearRead : Spin→ₗ[ℝ] ActualSpinHilbert where
  toFun := actualSpinHilbertOf
  map_add' u v := by
    apply (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin 4)).injective
    funext i
    fin_cases i <;> rfl
  map_smul' c z := by
    apply (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin 4)).injective
    funext i
    fin_cases i
    · change (c • z 0).re=c*(z 0).re
      simp
    · change (c • z 0).im=c*(z 0).im
      simp
    · change (c • z 1).re=c*(z 1).re
      simp
    · change (c • z 1).im=c*(z 1).im
      simp

def actualSpinHilbertLinearWrite : ActualSpinHilbert→ₗ[ℝ] Spin where
  toFun := actualSpinOfHilbert
  map_add' u v := by
    funext i
    fin_cases i <;> apply Complex.ext <;> rfl
  map_smul' c z := by
    funext i
    fin_cases i <;> apply Complex.ext
    · change c*z 0=(c • (⟨z 0,z 1⟩:ℂ)).re
      simp
    · change c*z 1=(c • (⟨z 0,z 1⟩:ℂ)).im
      simp
    · change c*z 2=(c • (⟨z 2,z 3⟩:ℂ)).re
      simp
    · change c*z 3=(c • (⟨z 2,z 3⟩:ℂ)).im
      simp

def actualSpinHilbertQLinear (q : NativeSpinQuaternion) : ActualSpinHilbert→ₗ[ℝ] ActualSpinHilbert :=
  actualSpinHilbertLinearRead.comp ((actualNativeQuaternionActionLinear q).comp actualSpinHilbertLinearWrite)

theorem actualSpinHilbertQLinear_norm (q : NativeSpinQuaternion) (hu : nativeSpinQNorm q=1)
    (z : ActualSpinHilbert) : ‖actualSpinHilbertQLinear q z‖=‖z‖ := by
  let v := actualSpinOfHilbert z
  change ‖actualSpinHilbertOf (nativeSpinQAction q v)‖=‖z‖
  have L := actual_spin_real_hilbert_pair (nativeSpinQAction q v) (nativeSpinQAction q v)
  have R := actual_spin_real_hilbert_pair v v
  have Z : actualSpinHilbertOf v=z := actualSpinHilbertOf_right_inverse z
  rw [real_inner_self_eq_norm_sq,actual_native_spin_quaternion_real_pair,hu,one_mul] at L
  rw [Z,real_inner_self_eq_norm_sq] at R
  nlinarith only [L,R,norm_nonneg (actualSpinHilbertOf (nativeSpinQAction q v)),norm_nonneg z]

def actualSpinHilbertQIsometry (q : NativeSpinQuaternion) (hu : nativeSpinQNorm q=1) :
    ActualSpinHilbert→ₗᵢ[ℝ] ActualSpinHilbert :=
  { toLinearMap := actualSpinHilbertQLinear q, norm_map' := actualSpinHilbertQLinear_norm q hu }

theorem actualSpinHilbertQIsometry_at_true_spinor (q : NativeSpinQuaternion)
    (hu : nativeSpinQNorm q=1) (z : Spin) :
    actualSpinHilbertQIsometry q hu (actualSpinHilbertOf z)=
      actualSpinHilbertOf (nativeSpinQAction q z) := by
  change actualSpinHilbertOf (nativeSpinQAction q (actualSpinOfHilbert (actualSpinHilbertOf z)))=_
  rw [actualSpinHilbertOf_left_inverse]

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def ActualC30RMarkedSpinLift.actualSpinHilbertChartChange (F : ActualC30RMarkedSpinLift A)
    (p q x : M) : ActualSpinHilbert→ₗᵢ[ℝ] ActualSpinHilbert := by
  classical
  exact if h : x∈(A.chart p).source∩(A.chart q).source then
    actualSpinHilbertQIsometry (F.lift p q x) (F.unit p q x h.1 h.2)
  else LinearIsometry.id

theorem ActualC30RMarkedSpinLift.actualSpinHilbertChartChange_reads_same_fibre
    (F : ActualC30RMarkedSpinLift A) {x : M} (p q : ActualC30RMarkedSpinLift.WrittenChart A x) (s : F.PhysicalFiber x) :
    actualSpinHilbertOf (F.read q s)=
      F.actualSpinHilbertChartChange p.val q.val x (actualSpinHilbertOf (F.read p s)) := by
  classical
  rw [ActualC30RMarkedSpinLift.actualSpinHilbertChartChange,
    dite_eq_left (show x∈(A.chart p.val).source∩(A.chart q.val).source from ⟨p.property,q.property⟩),
    actualSpinHilbertQIsometry_at_true_spinor,F.read_actual_overlap p q s]

#print axioms actualSpinHilbertQIsometry
#print axioms ActualC30RMarkedSpinLift.actualSpinHilbertChartChange_reads_same_fibre
end
end EMClassification.Tod3.SpinClifford
