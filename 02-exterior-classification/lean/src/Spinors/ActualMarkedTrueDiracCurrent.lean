import integration_tod3.SpinActualMarkedGlobalSmoothNull
import integration_tod3.SpinActualMarkedScalarGradientCovariance
import integration_tod3.SpinActualNativeFrameEnergyCurrent

/-! The real Dirac bilinear current from C30R is a genuine
vector of the common physical metric. Written in any other
actual chart, its components push by the very same Jacobian. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11500000

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def markedDiracBilinearCurrent (F : ActualC30RMarkedSpinLift A)
    (ψ : ∀ x,F.PhysicalFiber x) (p : M) (y : SpaceModel) : Tangent :=
  fun i=>hRe (clV (actualMarkedFrameRow (F.coframe p y) i)
    (F.chartDirac p (F.writtenSection ψ p) y)) (F.writtenSection ψ p y)

theorem actual_markedDiracBilinearCurrent_written_smooth
    (F : ActualC30RMarkedSpinLift A) (ψ : ∀ x,F.PhysicalFiber x)
    (C : F.SmoothSection ψ) (p : M) (i : Ix3) :
    ContDiffOn ℝ ∞ (fun y=>F.markedDiracBilinearCurrent ψ p y i) (A.chart p).target := by
  let u := F.writtenSection ψ p
  let d := F.chartDirac p u
  let row := fun y=>actualMarkedFrameRow (F.coframe p y) i
  let L := fun y : SpaceModel=>((0:ℝ),row y)
  have Ds (a : Fin 2) : ContDiffOn ℝ ∞ (fun y=>d y a) (A.chart p).target :=
    F.actual_marked_chartDirac_smooth p u (C p) a
  have rs (a : Fin 2) : ContDiffOn ℝ ∞ (fun y=>clV (row y) (d y) a) (A.chart p).target := by
    have E := actual_native_spin_quaternion_action_is_smooth L d contDiffOn_const
      (fun a=>F.markedInverseFrame_smooth p i a) Ds a
    refine E.congr (fun y _=>?_ )
    simp only [L,nativeSpinQAction,Complex.ofReal_zero,zero_smul,zero_add]
  exact actual_native_hRe_components_smooth (A.chart p).target
    (fun y=>clV (row y) (d y)) u rs (C p)

theorem actual_markedDiracBilinearCurrent_pushes_true_Jacobian
    (F : ActualC30RMarkedSpinLift A) (ψ : ∀ x,F.PhysicalFiber x)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (D : F.C1Section ψ) {p q x : M} (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) :
    (actualNativeSpatialJacobian (A.transition p q) (A.chart p x)).mulVec
      (F.markedDiracBilinearCurrent ψ p (A.chart p x))=
      F.markedDiracBilinearCurrent ψ q (A.chart q x) := by
  let y := A.chart p x
  let z := A.chart q x
  let P := F.coframe p y
  let Q := F.coframe q z
  let J := actualNativeSpatialJacobian (A.transition p q) y
  let L := F.lift p q x
  let u := F.writtenSection ψ p y
  let v := F.writtenSection ψ q z
  let d := F.chartDirac p (F.writtenSection ψ p) y
  let e := F.chartDirac q (F.writtenSection ψ q) z
  let row := fun i=>nativeSpinQRotate L (actualMarkedFrameRow P i)
  have Lu : nativeSpinQNorm L=1 := F.unit p q x hp hq
  have dL : nativeSpinQAction L d=e := F.actual_marked_dirac_two_chart_reads_agree ψ hp hq smooth D
  have uL : nativeSpinQAction L u=v := by
    change nativeSpinQAction L (F.writtenSection ψ p y)=F.writtenSection ψ q z
    rw [F.writtenSection_at_actual_point ψ hp,F.writtenSection_at_actual_point ψ hq]
    exact (F.read_actual_overlap ⟨p,hp⟩ ⟨q,hq⟩ (ψ x)).symm
  have rowT (a : Ix3) : (∑ i,J a i • row i)=actualMarkedFrameRow Q a :=
    actual_native_marked_inverse_frame_rows P Q J L
      (F.coframe_rank_in_own_target p ((A.chart p).map_source hp))
      (F.coframe_rank_in_own_target q ((A.chart q).map_source hq))
      Lu (F.physical p q x hp hq) a
  have iE (i : Ix3) : hRe (clV (actualMarkedFrameRow P i) d) u=hRe (clV (row i) e) v := by
    have E := actual_native_spin_quaternion_real_pair L (clV (actualMarkedFrameRow P i) d) u
    rw [actual_spin_unit_quaternion_intertwines L Lu,Lu,one_mul,dL,uL] at E
    exact E.symm
  let T := (actualNativeRealSpinPairLeft v).comp (actualNativeCliffordOnVector e)
  funext a
  change (∑ i,J a i*hRe (clV (actualMarkedFrameRow P i) d) u)=hRe (clV (actualMarkedFrameRow Q a) e) v
  simp_rw [iE]
  calc
    _=∑ i,T (J a i • row i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      rfl
    _=T (∑ i,J a i • row i) := (map_sum T _ _).symm
    _=_ := by rw [rowT]; rfl

#print axioms actual_markedDiracBilinearCurrent_written_smooth
#print axioms actual_markedDiracBilinearCurrent_pushes_true_Jacobian
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford
