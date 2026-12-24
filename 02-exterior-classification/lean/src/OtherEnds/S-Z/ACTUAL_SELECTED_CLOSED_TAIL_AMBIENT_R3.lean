import TOD6_OTHER_END_ACTUAL_TIMELIKE_TUBE_LIMIT_IN_DOC_R3
import TOD6_OTHER_END_ACTUAL_STATIONARY_REFERENCE_PAIRING_CONTINUOUS
import RAY_ACTUAL_SPHERE_BOUNDARY
import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_CLOSED_TAIL_R2
import TOD2_NORM_ACTUAL_EVENTUAL_STRICT_TIMELIKE_FROM_STOKES_R7
import TOD6_HORIZON_GENERATOR_ACTUAL_CONTINUOUS_STATIONARY_BARRIER_R3
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The *selected* true marked tail is closed even in the original
ambient spacetime. A potential horizon accumulation is ruled out by
the uniform physical stationary margin, not by assuming ambient
properness of an arbitrary asymptotically flat cut. -/
theorem ClassificationInput.other_end_actual_selected_closed_tail_is_closed_in_ambient
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃ R₀ > H.R, ∀ r ≥ R₀, IsClosed (H.selectedEnd.ι '' {x : SpaceModel | r ≤ ‖x‖}) := by
  obtain ⟨ε,hε,R,hMargin⟩ := H.norm_original_stationary_field_uniformly_timelike_near_actual_end
  obtain ⟨a,ha,hClosed⟩ := H.other_end_actual_arbitrary_marking_far_tails_are_closed H.selectedEnd
  let R₀ := max H.R (max a R) + 1
  have ho : H.R < R₀ := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have ha₀ : a ≤ R₀ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
  have hR₀ : R ≤ R₀ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨R₀,ho,?_⟩
  intro r hr
  let E := H.selectedEnd
  let A := E.ι '' {x : SpaceModel | r ≤ ‖x‖}
  have hTail : A ⊆ endTail E.ι H.R := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,ho.trans_le (hr.trans hx),rfl⟩
  have hSat : A ⊆ H.saturatedEnd := by
    intro x hx
    exact ⟨0,x,hTail hx,H.flow.zero x⟩
  apply isClosed_of_closure_subset
  intro p hp
  have hq : H.g p (H.T p) (H.T p) ≤ -ε := by
    apply closure_minimal (fun x hx => ?_) (isClosed_le H.actual_stationary_square_continuous continuous_const) hp
    obtain ⟨y,hy,rfl⟩ := hx
    exact hMargin y (hR₀.trans (hr.trans hy))
  have hq' : H.g p (H.T p) (H.T p) < 0 := hq.trans_lt (neg_neg_of_pos hε)
  have hv : H.g p (H.T p) (H.timeDirection p) ≤ 0 := by
    apply closure_minimal (fun x hx => ?_)
      (isClosed_le H.actual_stationary_reference_pairing_continuous continuous_const) hp
    obtain ⟨y,hy,rfl⟩ := hx
    exact (H.future_tail y (ho.trans_le (hr.trans hy))).2.le
  have hFuture : FutureTimelike H.g H.timeDirection p (H.T p) :=
    ⟨hq',lt_of_le_of_ne hv (actualTimelike_pair_ne_zero H.g H.lorentz p _ _ hq' (H.timelike_direction p))⟩
  have hOut : p ∈ H.outside :=
    H.other_end_actual_future_timelike_tube_limit_is_in_own_DOC (closure_mono hSat hp) hFuture
  let B := E.cutChart '' {x : SpaceModel | r ≤ ‖x‖}
  have hB : IsClosed B := hClosed r (ha₀.trans hr)
  have hBA : H.cut.inclusion '' B = A := by
    ext q
    constructor
    · rintro ⟨y,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,E.sameCut (ha.trans_le (ha₀.trans (hr.trans hx)))⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨E.cutChart x,⟨x,hx,rfl⟩,(E.sameCut (ha.trans_le (ha₀.trans (hr.trans hx)))).symm⟩
  have hRel := H.actualCutClosedImage_closedInOutside B hB
  rw [hBA] at hRel
  obtain ⟨V,hV,hEq⟩ := isClosed_induced_iff.mp hRel
  have hAV : A ⊆ V := by
    intro q hq
    let q' : H.outside := ⟨q,H.saturation_inside (hSat hq)⟩
    have hq' : q' ∈ (Subtype.val : H.outside → M) ⁻¹' A := hq
    rw [← hEq] at hq'
    exact hq'
  have hPV : p ∈ V := closure_minimal hAV hV hp
  let p' : H.outside := ⟨p,hOut⟩
  have hp' : p' ∈ (Subtype.val : H.outside → M) ⁻¹' V := hPV
  rw [hEq] at hp'
  exact hp'

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_selected_closed_tail_is_closed_in_ambient


