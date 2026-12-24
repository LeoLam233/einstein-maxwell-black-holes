import TOD6_OTHER_END_ACTUAL_TRUE_MARKED_PREFIX_AND_ITS_ORIGINAL_BOUNDED_TIME_RADIAL_SLAB
import TOD6_OTHER_END_ACTUAL_ORIGINAL_MARKED_UNIT_ARC_CONDITION_PRESERVED_BY_GERMS_AND_SIGNED_CLOCKS_R2
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- An incoming physical prefix and a locally translated signed chart that
agree as labelled germs give a single longer physical prefix. The choice
at the join is exact on an open neighbourhood, not merely C¹ matching. -/
theorem other_end_actual_matched_native_chart_splices_into_the_same_outward_prefix
    {Q : OriginalKIDEndContext (M:=M) (S:=S)} {x₀ : Q.raw.outside} {s A b δ : ℝ}
    (hb : 0<b) (hδ : 0<δ) (c k : ℝ→SpaceModel)
    (l m : ℝ→OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside))
    (hInf : 0≤deriv (fun z => ‖c z‖^2) 0)
    (hOld : ∀ t∈Icc 0 b, OtherEndOriginalSmallMarkedArcAt Q x₀ s A c l t)
    (hC : c=ᶠ[𝓝 b]k) (hL : l=ᶠ[𝓝 b]m)
    (hNew : ∀ t∈Icc b (b+δ), OtherEndOriginalSmallMarkedArcAt Q x₀ s A k m t) :
    OtherEndMarkedCornerPrefix Q x₀ s A (c 0) (l 0) (b+δ) (m (b+δ)) := by
  let u := fun z => if z≤b then c z else k z
  let v := fun z => if z≤b then l z else m z
  have hBefore (t : ℝ) (ht : t<b) : u=ᶠ[𝓝 t]c ∧ v=ᶠ[𝓝 t]l := by
    have hN : ∀ᶠ z in 𝓝 t,z<b := Iio_mem_nhds ht
    exact ⟨hN.mono (fun z hz => ite_eq_left (show z<b from hz).le),
      hN.mono (fun z hz => ite_eq_left (show z<b from hz).le)⟩
  have hAfter (t : ℝ) (ht : b<t) : u=ᶠ[𝓝 t]k ∧ v=ᶠ[𝓝 t]m := by
    have hN : ∀ᶠ z in 𝓝 t,b<z := Ioi_mem_nhds ht
    exact ⟨hN.mono (fun z hz => ite_eq_right (not_le.mpr (show b<z from hz))),
      hN.mono (fun z hz => ite_eq_right (not_le.mpr (show b<z from hz)))⟩
  have hAt : u=ᶠ[𝓝 b]k ∧ v=ᶠ[𝓝 b]m := by
    constructor
    · filter_upwards [hC] with z hz
      dsimp [u]
      split <;> first | exact hz | rfl
    · filter_upwards [hL] with z hz
      dsimp [v]
      split <;> first | exact hz | rfl
  have h0 := hBefore 0 hb
  have hRad : (fun z => ‖u z‖^2)=ᶠ[𝓝 0] (fun z => ‖c z‖^2) :=
    h0.1.mono (fun _ h => congrArg (fun x : SpaceModel => ‖x‖^2) h)
  refine ⟨u,v,h0.1.self_of_nhds,h0.2.self_of_nhds,(hAfter (b+δ) (by linarith)).2.self_of_nhds,?_,?_⟩
  · rw [hRad.deriv_eq]
    exact hInf
  · intro t ht
    rcases lt_trichotomy t b with h|h|h
    · exact (hOld t ⟨ht.1,h.le⟩).congr_germ (hBefore t h).1 (hBefore t h).2
    · subst t
      exact (hNew b ⟨le_rfl,by linarith⟩).congr_germ hAt.1 hAt.2
    · exact (hNew t ⟨h.le,ht.2⟩).congr_germ (hAfter t h).1 (hAfter t h).2

end
end EMClassification
#print axioms EMClassification.other_end_actual_matched_native_chart_splices_into_the_same_outward_prefix
