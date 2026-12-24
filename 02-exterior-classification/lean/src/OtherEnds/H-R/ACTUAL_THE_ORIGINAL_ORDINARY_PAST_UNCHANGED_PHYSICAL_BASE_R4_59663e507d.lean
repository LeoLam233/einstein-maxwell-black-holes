import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_TIME_REVERSAL_NEGATES_THE_TRUE_TANGENT_PHASE_CONTINUOUSLY_AND_TRANSFERS_THE_COMPLETE_UNIT_NULL_EQUATION_WITH_THE_SAME_AUXILIARY_OBSERVER_R4
import TOD6_HORIZON_ACTUAL_ORIGINAL_CUT_MINIMAL_TRICHOTOMY_R4
import TOD6_HORIZON_ACTUAL_ORIGINAL_UNIT_NULL_MINIMAL_FLOW_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem other_end_actual_original_phase_reversal_is_involutive {N:Type*} :
    Function.Involutive (@originalVisibleHorizonReversePhase N) := by
  rintro ⟨⟨b,v⟩⟩
  change (⟨(b,-(-v))⟩:OriginalHorizonPhase N)=⟨(b,v)⟩
  rw [neg_neg]

/-- Reverse inside the very same minimal physical planet. Every lifted
phase belongs to the image of the original marked set, every base is
unchanged, and the reversed time is the original time with the opposite
sign. The theorem does not extract a new minimal set. -/
theorem ClassificationInput.other_end_actual_ordinary_past_minimal_component_carries_true_compact_future_unit_flow_for_the_reversed_matter_field
    (H:ClassificationInput (M:=M) (S:=S)) (O:(p:M)→TVec p) (K:Set M)
    (T:Set (OriginalHorizonPhase M)) (hT:T⊆H.originalAuxUnitNullPhysicalPhase O K)
    (φ:StationaryFlow T) (hφ:∀ x:T,∀ t:ℝ,H.OriginalNormalizedNullAt O (fun s:ℝ => (φ.eval s x).val.raw) t)
    (L:Set T) (hL:IsCompact L) (hN:L.Nonempty) (hInv:∀ t:ℝ,MapsTo (φ.eval t) L L)
    (hMinus:∀ z∈L,z.val.raw.1∈H.Hminus) :
    let A:=(fun z:T => originalVisibleHorizonReversePhase z.val) '' L
    IsCompact A ∧ A.Nonempty ∧ A⊆H.horizonTimeReverse.originalAuxUnitNullPhysicalPhase O K ∧
      (∀ y:A,y.val.raw.1∈H.horizonTimeReverse.HplusClosed ∧
        y.val.raw.1∈chronoFuture H.horizonTimeReverse.g H.horizonTimeReverse.timeDirection H.horizonTimeReverse.saturatedEnd) ∧
      ∃ flow:A→ℝ→A,(∀ y:A,flow y 0=y) ∧
        (∀ y:A,∀ t:ℝ,H.horizonTimeReverse.OriginalNormalizedNullAt O (fun s:ℝ => (flow y s).val.raw) t) ∧
        ∀ y:A,∀ t:ℝ,∀ z:T,originalVisibleHorizonReversePhase z.val=y.val →
          (flow y t).val=originalVisibleHorizonReversePhase (φ.eval (-t) z).val := by
  classical
  let R:OriginalHorizonPhase M→OriginalHorizonPhase M:=originalVisibleHorizonReversePhase
  let A:=(fun z:T => R z.val) '' L
  let pick:=fun y:A => Classical.choose y.property
  have hy (y:A):pick y∈L ∧ R (pick y).val=y.val := Classical.choose_spec y.property
  let flow:=fun (y:A) (s:ℝ) => (⟨R (φ.eval (-s) (pick y)).val,φ.eval (-s) (pick y),hInv (-s) (hy y).1,rfl⟩:A)
  have hR:Continuous R:=other_end_actual_phase_time_reversal_is_continuous_in_the_genuine_original_tangent_phase_topology
  have hZero (y:A):flow y 0=y:=by
    apply Subtype.ext
    change R (φ.eval (-(0:ℝ)) (pick y)).val=y.val
    rw [neg_zero,φ.zero]
    exact (hy y).2
  have hOrbit (y:A) := H.other_end_actual_reversing_the_original_unit_null_orbit_solves_the_same_native_equation_for_the_past_sheet
    O K (fun s:ℝ => (φ.eval s (pick y)).val.raw) (hφ (pick y)) (fun s => hT (φ.eval s (pick y)).property)
  refine ⟨hL.image (hR.comp continuous_subtype_val),hN.image _,?_,?_,flow,hZero,?_,?_⟩
  · intro y hmy
    let Y:A:=⟨y,hmy⟩
    have hh:(flow Y 0).val∈H.horizonTimeReverse.originalAuxUnitNullPhysicalPhase O K := (hOrbit Y).2 0
    rwa [hZero Y] at hh
  · intro y
    have hM:=hMinus (pick y) (hy y).1
    have hBase' : (R (pick y).val).raw.1=y.val.raw.1 := congrArg (fun q:OriginalHorizonPhase M => q.raw.1) (hy y).2
    have hBase : (pick y).val.raw.1=y.val.raw.1 := hBase'
    rw [H.horizonTimeReverse_future_horizon,H.horizonTimeReverse_chronoFuture,← hBase]
    exact hM
  · intro y t
    exact (hOrbit y).1 t
  · intro y t z hz
    have he : pick y=z:=Subtype.ext (other_end_actual_original_phase_reversal_is_involutive.injective ((hy y).2.trans hz.symm))
    change R (φ.eval (-t) (pick y)).val=R (φ.eval (-t) z).val
    rw [he]

end
end EMClassification
#print axioms EMClassification.other_end_actual_original_phase_reversal_is_involutive
#print axioms EMClassification.ClassificationInput.other_end_actual_ordinary_past_minimal_component_carries_true_compact_future_unit_flow_for_the_reversed_matter_field
