import integration_tod3.PairedFluxActualDoubleTileReaders
import integration_tod3.PairedFluxActualPhysicalSeam

/-! The switched current lives only on the original open half.
One actual closed half collar suffices: the scalar cutoff is
smooth across the double, but the current's off-half extension
is zero and need not have a matched derivative. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinCompactness SpinWeak RestHarmonic
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M] {A : ActualSpatialMetricAtlas M}

omit [BorelSpace M] [Nonempty M] [SecondCountableTopology M] in
theorem ActualNativeSwitchedCollar.face_zero_at_support_of_same_cutoff
    (C : ActualNativeSwitchedCollar A) (s : ℝ)
    (h : ∀ q,C.cutoff (actualSpaceCubeCL.symm (q,s))≠0→
      actualNativeSpinCollarFace (A.metric C.p) C.field s q=0) :
    C.face s=0 := by
  unfold ActualNativeSwitchedCollar.face
  have V (q : ℝ×ℝ) : C.cutoff (actualSpaceCubeCL.symm (q,s))*
      actualNativeSpinCollarFace (A.metric C.p) C.field s q=0 := by
    by_cases c : C.cutoff (actualSpaceCubeCL.symm (q,s))=0
    · rw [c,zero_mul]
    · rw [h q c,mul_zero]
  simp only [V,integral_zero]

omit [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] in
theorem actual_piecewise_zero_copy_test_is_zero_off_own_half_and_support
    (W : Set M) (d : M→ℝ) (j : M→SpaceModel) (c : M→ℝ) (x : M)
    (zero : ∀ z∉W,d z=0 ∧ j z=0) (off : x∉tsupport c∩W) :
    actualPiecewiseSwitchedWeightedAt (A:=A) d j c x=0 := by
  by_cases h : x∈W
  · exact actual_piecewise_physical_cutoff_current_zero_off_support d j c
      (fun t=>off ⟨t,h⟩)
  · have J := zero x h
    simp [actualPiecewiseSwitchedWeightedAt,J.1,J.2]

theorem actual_one_original_half_collar_test_integral_zero_on_full_double
    (W : Set M) (d : M→ℝ) (j : M→SpaceModel) (c : M→ℝ)
    (zero : ∀ z∉W,d z=0 ∧ j z=0)
    (C : ActualNativeSwitchedCollar A) (supp : tsupport c∩W⊆C.U)
    (read : actualPiecewiseSwitchedWeightedAt (A:=A) d j c=ᵐ[A.volume.restrict C.U] C.physicalBorelReader)
    (ends : C.face C.far=C.face C.near) :
    Integrable (actualPiecewiseSwitchedWeightedAt (A:=A) d j c) A.volume ∧
    (∫ x,actualPiecewiseSwitchedWeightedAt (A:=A) d j c x ∂A.volume)=0 := by
  let v := actualPiecewiseSwitchedWeightedAt (A:=A) d j c
  obtain ⟨rm,rI⟩ := C.physicalBorelReader_integrable
  have V : C.U.indicator v=v := by
    funext x
    by_cases hx : x∈C.U
    · exact indicator_of_mem hx _
    · exact (indicator_of_notMem hx _).trans
        (actual_piecewise_zero_copy_test_is_zero_off_own_half_and_support W d j c x zero
          (fun t=>hx (supp t))).symm
  have I : IntegrableOn v C.U A.volume := rI.congr read.symm
  refine ⟨?_,?_⟩
  · change Integrable v A.volume
    rw [←V]
    exact (integrable_indicator_iff C.meas).mpr I
  · change (∫ x,v x ∂A.volume)=0
    calc
      _=(∫ x,C.U.indicator v x ∂A.volume) := integral_congr_ae (Eventually.of_forall (fun x=>(congrFun V x).symm))
      _=0 := by
        rw [integral_indicator C.meas]
        rw [integral_congr_ae read,C.actual_Stokes_in_common_volume C.physicalBorelReader rm
          (fun x hx=>C.physicalBorelReader_true hx),ends,sub_self]

#print axioms ActualNativeSwitchedCollar.face_zero_at_support_of_same_cutoff
#print axioms actual_piecewise_zero_copy_test_is_zero_off_own_half_and_support
#print axioms actual_one_original_half_collar_test_integral_zero_on_full_double
end
end EMClassification.Tod3.SwitchedFlux