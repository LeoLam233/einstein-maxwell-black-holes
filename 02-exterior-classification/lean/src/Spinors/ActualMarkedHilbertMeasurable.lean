import integration_tod3.SpinActualMarkedHilbertFrames
import integration_tod3.SpinActualMarkedSectionDerivative
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-! The coordinate frame chosen for L² is only Borel, and really is
Borel: a physical spinor continuous in all written charts has a
measurable selected-frame Hilbert representative on the same M. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {A : ActualSpatialMetricAtlas M}

namespace ActualSpinBorelPartition

omit [BorelSpace M] in
theorem readHilbert_on_piece (B : ActualSpinBorelPartition A)
    (F : ActualC30RMarkedSpinLift A) (s : ∀ x,F.PhysicalFiber x)
    {x : M} {n : ℕ} (hx : x∈B.piece n) :
    B.readHilbert F s x=actualSpinHilbertOf (F.writtenSection s (B.p n) (A.chart (B.p n) x)) := by
  have E : B.chosenChart x=(⟨B.p n,B.inside n hx⟩ : ActualC30RMarkedSpinLift.WrittenChart A x) :=
    Subtype.ext (congrArg B.p (B.index_of_belongs hx))
  unfold readHilbert
  rw [E,F.writtenSection_at_actual_point s (B.inside n hx)]

theorem readHilbert_measurable_of_written_continuous (B : ActualSpinBorelPartition A)
    (F : ActualC30RMarkedSpinLift A) (s : ∀ x,F.PhysicalFiber x)
    (C : ∀ p a,ContinuousOn (fun y=>F.writtenSection s p y a) (A.chart p).target) :
    Measurable (B.readHilbert F s) := by
  let V (n : ℕ) (x : M) := actualSpinHilbertOf (F.writtenSection s (B.p n) (A.chart (B.p n) x))
  have Wm (n : ℕ) : Measurable (fun x : B.piece n=>V n x.val) := by
    let e := A.chart (B.p n)
    let U := e.target
    have H : ContinuousOn (F.writtenSection s (B.p n)) U := by
      rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt]
      intro y
      exact continuousAt_pi.mpr (fun a=>
        ((continuousOn_iff_continuous_domRestrict.mp (C (B.p n) a)).continuousAt))
    have K : ContinuousOn e (B.piece n) := e.continuousOn.mono (B.inside n)
    have CZ : ContinuousOn (V n) (B.piece n) := actual_spin_hilbert_read_continuous.comp_continuousOn
      (H.comp K (fun x hx=>e.map_source (B.inside n hx)))
    exact (continuousOn_iff_continuous_domRestrict.mp CZ).measurable
  intro t ht
  have E : (B.readHilbert F s) ⁻¹' t=
      ⋃ n,((Subtype.val : B.piece n→M) '' ((fun x : B.piece n=>V n x.val) ⁻¹' t)) := by
    ext x
    constructor
    · intro hx
      let n := B.index x
      have h := B.belongs_to_index x
      refine mem_iUnion.mpr ⟨n,⟨⟨x,h⟩,?_ ,rfl⟩⟩
      change V n x∈t
      have E₀ : B.readHilbert F s x=V n x :=
        B.readHilbert_on_piece F s (show x∈B.piece n from h)
      exact E₀ ▸ hx
    · intro h
      obtain ⟨n,⟨w,hw,rfl⟩⟩ := mem_iUnion.mp h
      change B.readHilbert F s w.val∈t
      rw [B.readHilbert_on_piece F s w.property]
      exact hw
  rw [E]
  exact MeasurableSet.iUnion (fun n=>
    ((MeasurableEmbedding.subtype_coe (B.measurablePiece n)).measurableSet_image).mpr (ht.preimage (Wm n)))

omit [BorelSpace M] in
theorem readHilbert_norm_sq_same_fibre (B : ActualSpinBorelPartition A)
    (F : ActualC30RMarkedSpinLift A) (s : ∀ x,F.PhysicalFiber x) (x : M) :
    ‖B.readHilbert F s x‖^2=F.squaredNorm (s x) := by
  rw [←real_inner_self_eq_norm_sq]
  exact (B.chosen_hilbert_inner_same_arbitrary_physical_frame F s s (B.chosenChart x)).trans
    (F.squaredNorm_same_true_frame (B.chosenChart x) (s x)).symm

#print axioms readHilbert_on_piece
#print axioms readHilbert_measurable_of_written_continuous
#print axioms readHilbert_norm_sq_same_fibre
end ActualSpinBorelPartition
end
end EMClassification.Tod3.SpinClifford