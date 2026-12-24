import integration_tod3.SpinActualRestrictedPhysicalVolume
import integration_tod3.SpinActualNormalizedPhysicalCore

/-! Restrict an actual marked spin section to one original open
physical core. Both charts and fibre transitions are inherited
from the ambient section; actual h-volume and normalized mass
are unchanged under restriction. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 14100000

namespace ActualC30RMarkedSpinLift

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def restrictPhysicalSection
    (F : ActualC30RMarkedSpinLift A) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (ψ : ∀ x,F.PhysicalFiber x) :
    ∀ x : U,(F.restrictOpenPhysical U Uo).PhysicalFiber x := fun x=>
  (F.restrictOpenPhysical U Uo).write ⟨x,(A.restrictOpen U Uo).memSource x⟩
    (F.read ⟨x.val,A.memSource x.val⟩ (ψ x.val))

theorem restrictPhysicalSection_reads_same_actual_frame
    (F : ActualC30RMarkedSpinLift A) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (ψ : ∀ x,F.PhysicalFiber x) (x p : U) (hp : x∈((A.restrictOpen U Uo).chart p).source) :
    let R := F.restrictOpenPhysical U Uo
    let ho := A.restrictOpenChart_mem_ambient U Uo p x hp
    R.read (⟨p,hp⟩ : WrittenChart (A.restrictOpen U Uo) x) (F.restrictPhysicalSection U Uo ψ x)=
      F.read (⟨p.val,ho⟩ : WrittenChart A x.val) (ψ x.val) := by
  intro R ho
  let r : WrittenChart (A.restrictOpen U Uo) x := ⟨x,(A.restrictOpen U Uo).memSource x⟩
  let s : WrittenChart (A.restrictOpen U Uo) x := ⟨p,hp⟩
  let r₀ : WrittenChart A x.val := ⟨x.val,A.memSource x.val⟩
  let s₀ : WrittenChart A x.val := ⟨p.val,ho⟩
  let z := F.restrictPhysicalSection U Uo ψ x
  have base : R.read r z=F.read r₀ (ψ x.val) := R.read_write_in_own_chart r _
  change R.read s z=F.read s₀ (ψ x.val)
  calc
    _=nativeSpinQAction (R.lift r.val s.val x) (R.read r z) := R.read_actual_overlap r s z
    _=nativeSpinQAction (F.lift r₀.val s₀.val x.val) (F.read r₀ (ψ x.val)) :=
      congrArg (nativeSpinQAction (F.lift r₀.val s₀.val x.val)) base
    _=_ := (F.read_actual_overlap r₀ s₀ (ψ x.val)).symm

theorem restrictPhysicalSection_written_same_native_spinor
    (F : ActualC30RMarkedSpinLift A) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (ψ : ∀ x,F.PhysicalFiber x) (p : U) (y : SpaceModel)
    (hy : y∈((A.restrictOpen U Uo).chart p).target) :
    (F.restrictOpenPhysical U Uo).writtenSection (F.restrictPhysicalSection U Uo ψ) p y=
      F.writtenSection ψ p.val y := by
  let R := F.restrictOpenPhysical U Uo
  let e := (A.restrictOpen U Uo).chart p
  let x := e.symm y
  have hx : x∈e.source := e.map_target hy
  have h := A.restrictOpenChart_mem_ambient U Uo p x hx
  have xe : (A.chart p.val) x.val=y := by
    rw [←A.restrictOpenChart_apply U Uo p x]
    exact e.right_inv hy
  have a := R.writtenSection_at_actual_point (F.restrictPhysicalSection U Uo ψ) hx
  have b := F.writtenSection_at_actual_point ψ h
  rw [show e x=y from e.right_inv hy] at a
  rw [xe] at b
  exact a.trans ((F.restrictPhysicalSection_reads_same_actual_frame U Uo ψ x p hx).trans b.symm)

theorem restrictPhysicalSection_smooth_same_atlas
    (F : ActualC30RMarkedSpinLift A) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (ψ : ∀ x,F.PhysicalFiber x) (S : F.SmoothSection ψ) :
    (F.restrictOpenPhysical U Uo).SmoothSection (F.restrictPhysicalSection U Uo ψ) := by
  intro p j
  have h : ((A.restrictOpen U Uo).chart p).target⊆(A.chart p.val).target := by
    change (A.restrictOpenChart U Uo p).target⊆_
    rw [A.restrictOpenChart_target]
    exact inter_subset_left
  exact ((S p.val j).mono h).congr fun y hy=>congrFun
    (F.restrictPhysicalSection_written_same_native_spinor U Uo ψ p y hy) j

theorem restrictPhysicalSection_same_squared_pointwise_norm
    (F : ActualC30RMarkedSpinLift A) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (ψ : ∀ x,F.PhysicalFiber x) (x : U) :
    (F.restrictOpenPhysical U Uo).squaredNorm (F.restrictPhysicalSection U Uo ψ x)=
      F.squaredNorm (ψ x.val) := by
  let R := F.restrictOpenPhysical U Uo
  let r : WrittenChart (A.restrictOpen U Uo) x := ⟨x,(A.restrictOpen U Uo).memSource x⟩
  let r₀ : WrittenChart A x.val := ⟨x.val,A.memSource x.val⟩
  rw [R.squaredNorm_same_true_frame r,F.squaredNorm_same_true_frame r₀]
  exact congrArg sqSpin (R.read_write_in_own_chart r _)

theorem restrictPhysicalSection_same_growing_core_amplitude
    (F : ActualC30RMarkedSpinLift A) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x) (x : U) :
    (F.restrictOpenPhysical U Uo).actualGrowingCoreAmplitude (τ ∘ Subtype.val)
      (F.restrictPhysicalSection U Uo ψ) x=F.actualGrowingCoreAmplitude τ ψ x.val := by
  let R := F.restrictOpenPhysical U Uo
  unfold actualGrowingCoreAmplitude markedPhysicalNormalizedSpinor
  rw [R.actual_marked_physical_spin_norm_mul_real,F.actual_marked_physical_spin_norm_mul_real]
  unfold markedPhysicalSpinRegularizer markedPhysicalSpinNorm
  rw [F.restrictPhysicalSection_same_squared_pointwise_norm U Uo ψ x]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]

theorem restrictPhysicalSection_same_growing_core_L2_mass
    (F : ActualC30RMarkedSpinLift A) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x)
    (m : AEStronglyMeasurable (fun x=>(F.actualGrowingCoreAmplitude τ ψ x)^2) (A.volume.restrict U)) :
    (F.restrictOpenPhysical U Uo).actualGrowingCoreUnscaledL2 (A.restrictOpen U Uo).volume
      (τ ∘ Subtype.val) (F.restrictPhysicalSection U Uo ψ)=
      F.actualGrowingCoreUnscaledL2 (A.volume.restrict U) τ ψ := by
  let Q := fun x=>(F.actualGrowingCoreAmplitude τ ψ x)^2
  have V := A.actual_open_subatlas_volume_is_restriction_of_same_physical_volume U Uo
  have I := integral_map V.measurable.aemeasurable
    (show AEStronglyMeasurable Q (Measure.map Subtype.val (A.restrictOpen U Uo).volume) from V.map_eq.symm ▸ m)
  rw [V.map_eq] at I
  unfold actualGrowingCoreUnscaledL2 actualScalarL2Size
  apply congrArg Real.sqrt
  calc
    _=∫ x : U,Q x.val ∂(A.restrictOpen U Uo).volume := by
      apply integral_congr_ae
      exact ae_of_all _ fun x=>congrArg (fun w : ℝ=>w^2)
        (F.restrictPhysicalSection_same_growing_core_amplitude U Uo τ ψ x)
    _=_ := I.symm

#print axioms restrictPhysicalSection_reads_same_actual_frame
#print axioms restrictPhysicalSection_written_same_native_spinor
#print axioms restrictPhysicalSection_smooth_same_atlas
#print axioms restrictPhysicalSection_same_squared_pointwise_norm
#print axioms restrictPhysicalSection_same_growing_core_amplitude
#print axioms restrictPhysicalSection_same_growing_core_L2_mass
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford
