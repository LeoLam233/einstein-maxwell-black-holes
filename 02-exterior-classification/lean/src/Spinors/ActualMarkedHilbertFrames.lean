import integration_tod3.SpinActualMarkedPhysicalNormIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A countable Borel partition subordinate to the actual metric
atlas gives a measurable frame on the same marked spin fibres.
The fibre Hilbert norm is the true complex two-spinor norm, with
no arbitrary globally smooth trivialization. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000

abbrev ActualSpinHilbert := EuclideanSpace ℝ (Fin 4)

def actualSpinHilbertOf (z : Spin) : ActualSpinHilbert :=
  (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin 4)).symm ![(z 0).re,(z 0).im,(z 1).re,(z 1).im]

def actualSpinOfHilbert (z : ActualSpinHilbert) : Spin :=
  ![⟨z 0,z 1⟩,⟨z 2,z 3⟩]

theorem actualSpinHilbertOf_left_inverse (z : Spin) :
    actualSpinOfHilbert (actualSpinHilbertOf z)=z := by
  funext i
  fin_cases i <;> apply Complex.ext <;> rfl

theorem actualSpinHilbertOf_right_inverse (z : ActualSpinHilbert) :
    actualSpinHilbertOf (actualSpinOfHilbert z)=z := by
  apply (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin 4)).injective
  funext i
  fin_cases i <;> rfl

theorem actual_spin_real_hilbert_pair (z w : Spin) :
    inner ℝ (actualSpinHilbertOf z) (actualSpinHilbertOf w)=hRe z w := by
  have f1 : Fin.succ (0:Fin 3)=(1:Fin 4) := rfl
  have f2 : (Fin.succ (0:Fin 2)).succ=(2:Fin 4) := rfl
  have f3 : (Fin.succ (0:Fin 1)).succ.succ=(3:Fin 4) := rfl
  rw [PiLp.inner_apply,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change (w 0).re*(z 0).re+((w 0).im*(z 0).im+((w 1).re*(z 1).re+(w 1).im*(z 1).im))=_
  simp only [hRe]
  ring

theorem actual_spin_hilbert_read_continuous : Continuous actualSpinHilbertOf := by
  have H : Continuous (fun z : Spin=> ![(z 0).re,(z 0).im,(z 1).re,(z 1).im]) := by
    rw [continuous_iff_continuousAt]
    intro z
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact (Complex.continuous_re.comp (continuous_apply 0)).continuousAt
    · exact (Complex.continuous_im.comp (continuous_apply 0)).continuousAt
    · exact (Complex.continuous_re.comp (continuous_apply 1)).continuousAt
    · exact (Complex.continuous_im.comp (continuous_apply 1)).continuousAt
  exact (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin 4)).symm.continuous.comp H

theorem actual_native_spin_quaternion_real_pair (q : NativeSpinQuaternion) (z w : Spin) :
    hRe (nativeSpinQAction q z) (nativeSpinQAction q w)=nativeSpinQNorm q*hRe z w := by
  unfold nativeSpinQAction nativeSpinQNorm
  spin_components

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] {A : ActualSpatialMetricAtlas M}

structure ActualSpinBorelPartition (A : ActualSpatialMetricAtlas M) where
  p : ℕ→M
  piece : ℕ→Set M
  measurablePiece : ∀ n,MeasurableSet (piece n)
  inside : ∀ n,piece n⊆(A.chart (p n)).source
  disjoint : Pairwise (fun i j=>Disjoint (piece i) (piece j))
  cover : (⋃ n,piece n)=univ

theorem ActualSpatialMetricAtlas.actual_spin_borel_partition_nonempty
    [BorelSpace M] [Nonempty M] [SecondCountableTopology M] (A : ActualSpatialMetricAtlas M) :
    Nonempty (ActualSpinBorelPartition A) := by
  let U := fun p : M=>(A.chart p).source
  have op (p : M) : IsOpen (U p) := (A.chart p).open_source
  have covers : univ⊆⋃ p,U p := fun x _=>mem_iUnion.mpr ⟨x,A.memSource x⟩
  obtain ⟨n,hn⟩ := isLindelof_univ.indexed_countable_subcover U op covers
  obtain ⟨P,hP,hPsub,hPdisj,hPcover⟩ := rayFlux_disjoint_borel_pieces univ (U ∘ n)
      MeasurableSet.univ (fun m=>(op (n m)).measurableSet) hn
  exact ⟨⟨n,P,hP,hPsub,hPdisj,hPcover⟩⟩

namespace ActualSpinBorelPartition
variable (B : ActualSpinBorelPartition A)

def index (x : M) : ℕ :=
  Classical.choose (mem_iUnion.mp (show x∈⋃ n,B.piece n from B.cover.symm ▸ mem_univ x))

theorem belongs_to_index (x : M) : x∈B.piece (B.index x) := by
  unfold index
  exact Classical.choose_spec (mem_iUnion.mp (show x∈⋃ n,B.piece n from B.cover.symm ▸ mem_univ x))

theorem index_of_belongs {x : M} {n : ℕ} (hx : x∈B.piece n) : B.index x=n := by
  by_contra e
  exact Set.disjoint_left.mp (B.disjoint e) (B.belongs_to_index x) hx

def chosenChart (x : M) : ActualC30RMarkedSpinLift.WrittenChart A x :=
  ⟨B.p (B.index x),B.inside _ (B.belongs_to_index x)⟩

def readHilbert (F : ActualC30RMarkedSpinLift A) (s : ∀ x,F.PhysicalFiber x) (x : M) :
    ActualSpinHilbert := actualSpinHilbertOf (F.read (B.chosenChart x) (s x))

def writeHilbert (F : ActualC30RMarkedSpinLift A) (v : M→ActualSpinHilbert) (x : M) :
    F.PhysicalFiber x := F.write (B.chosenChart x) (actualSpinOfHilbert (v x))

theorem chosen_read_write_inverse (F : ActualC30RMarkedSpinLift A) (v : M→ActualSpinHilbert) :
    B.readHilbert F (B.writeHilbert F v)=v := by
  funext x
  unfold readHilbert writeHilbert
  rw [F.read_write_in_own_chart,actualSpinHilbertOf_right_inverse]

theorem chosen_write_read_inverse (F : ActualC30RMarkedSpinLift A) (s : ∀ x,F.PhysicalFiber x) :
    B.writeHilbert F (B.readHilbert F s)=s := by
  funext x
  unfold readHilbert writeHilbert
  rw [actualSpinHilbertOf_left_inverse,F.write_read_in_own_chart]

theorem chosen_hilbert_inner_same_arbitrary_physical_frame
    (F : ActualC30RMarkedSpinLift A) (s t : ∀ x,F.PhysicalFiber x) {x : M}
    (p : ActualC30RMarkedSpinLift.WrittenChart A x) :
    inner ℝ (B.readHilbert F s x) (B.readHilbert F t x)=hRe (F.read p (s x)) (F.read p (t x)) := by
  unfold readHilbert
  rw [actual_spin_real_hilbert_pair,F.read_actual_overlap p (B.chosenChart x) (s x),
    F.read_actual_overlap p (B.chosenChart x) (t x),actual_native_spin_quaternion_real_pair,
    F.unit _ _ _ p.property (B.chosenChart x).property,one_mul]

#print axioms chosen_read_write_inverse
#print axioms chosen_write_read_inverse
#print axioms chosen_hilbert_inner_same_arbitrary_physical_frame
end ActualSpinBorelPartition
#print axioms ActualSpatialMetricAtlas.actual_spin_borel_partition_nonempty
end
end EMClassification.Tod3.SpinClifford