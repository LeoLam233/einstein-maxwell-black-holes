import TOD6_OTHER_END_ACTUAL_ORIGINAL_CUT_COMPONENT_PREIMAGE_OPEN_R2
import TOD6_OTHER_END_ACTUAL_CARTESIAN_DOUBLE_ARRIVAL_COMPACT_R2
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

/-- Cartesian bookkeeping on the original component only: both time
functions are continuous on its genuine open preimage, and the radial
and causal cuts are the exact compact windows. -/
theorem other_end_actual_original_component_cartesian_window_package
    (H : ClassificationInput (M:=M) (S:=S))
    (x₀ : H.outside) (hx₀ : x₀ ∈ H.cutInExterior)
    (x : SpaceModel) (hx : H.R < ‖x‖) (B : Set H.outside)
    (hB : IsCompact B) (hne : B.Nonempty) (hTail : ∀ q ∈ B, q.val ∈ endTail H.selectedEnd.ι H.R)
    (A : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) :
    let O := {u : SpaceModel | A.R₀ < ‖u‖ ∧ ∃ p ∈ H.cutComponent x₀, p.val = A.ι u}
    ∃ R₁ > A.R₀, ∃ a b : SpaceModel → ℝ, IsOpen O ∧ ContinuousOn a O ∧ ContinuousOn b O ∧
      (∀ u ∈ O, ∀ p : H.outside, p.val = A.ι u →
        a u = H.otherEndActualForwardArrival B p ∧ b u = H.otherEndActualBackwardArrival B p) ∧
      ∀ r ≥ R₁, ∀ t : ℝ, IsCompact {u | u ∈ O ∧ r ≤ ‖u‖ ∧ a u ≤ t ∧ b u ≤ t} := by
  classical
  intro O
  let S₀ := H.cutComponent x₀
  let incl : O → H.outside := fun u =>
    ⟨A.ι u.val, by
      obtain ⟨p,hp,he⟩ := u.property.2
      exact he ▸ p.property⟩
  have hInc : Continuous incl := by
    have h₁ : ContinuousOn A.ι O := A.smooth.continuousOn.mono fun _ hu => hu.1
    exact (continuousOn_iff_continuous_domRestrict.mp h₁).subtype_mk _
  let a : SpaceModel → ℝ := fun u => if hu : u ∈ O then
    H.otherEndActualForwardArrival B (incl ⟨u,hu⟩) else 0
  let b : SpaceModel → ℝ := fun u => if hu : u ∈ O then
    H.otherEndActualBackwardArrival B (incl ⟨u,hu⟩) else 0
  have hA := (H.other_end_actual_forward_arrival_continuous_and_attained x hx B hB hne hTail).1
  have hB' := (H.other_end_actual_backward_arrival_continuous_and_attained x hx B hB hne hTail).1
  have ha : ContinuousOn a O := continuousOn_iff_continuous_domRestrict.mpr (by
    have he : (fun u : O => a u.val) = H.otherEndActualForwardArrival B ∘ incl := by
      funext u
      exact dite_eq_left u.property
    change Continuous (fun u : O => a u.val)
    rw [he]
    exact hA.comp hInc)
  have hb : ContinuousOn b O := continuousOn_iff_continuous_domRestrict.mpr (by
    have he : (fun u : O => b u.val) = H.otherEndActualBackwardArrival B ∘ incl := by
      funext u
      exact dite_eq_left u.property
    change Continuous (fun u : O => b u.val)
    rw [he]
    exact hB'.comp hInc)
  obtain ⟨R₁,hR₁,hComp⟩ := H.other_end_actual_marked_cut_double_arrival_labels_compact
    x hx B hB hne hTail A S₀ (H.cutComponent_closed x₀ hx₀)
  have hRead (u : SpaceModel) (hu : u ∈ O) (p : H.outside) (hp : p.val = A.ι u) :
      a u = H.otherEndActualForwardArrival B p ∧ b u = H.otherEndActualBackwardArrival B p := by
    have he : incl ⟨u,hu⟩ = p := Subtype.ext hp.symm
    change (if h : u ∈ O then H.otherEndActualForwardArrival B (incl ⟨u,h⟩) else 0) = _ ∧
       (if h : u ∈ O then H.otherEndActualBackwardArrival B (incl ⟨u,h⟩) else 0) = _
    rw [dite_eq_left hu,dite_eq_left hu,he]
    exact ⟨rfl,rfl⟩
  refine ⟨R₁,hR₁,a,b,H.other_end_original_cut_component_preimage_is_open A x₀,ha,hb,hRead,?_⟩
  intro r hr t
  have he : {u | u ∈ O ∧ r ≤ ‖u‖ ∧ a u ≤ t ∧ b u ≤ t} =
      {u : SpaceModel | r ≤ ‖u‖ ∧ ∃ p ∈ S₀, p.val = A.ι u ∧
        H.otherEndActualForwardArrival B p ≤ t ∧ H.otherEndActualBackwardArrival B p ≤ t} := by
    ext u
    constructor
    · rintro ⟨hu,hRad,hA,hB'⟩
      have hu' := hu
      obtain ⟨_,p,hp,he⟩ := hu'
      obtain ⟨ha,hb⟩ := hRead u hu p he
      exact ⟨hRad,p,hp,he,ha ▸ hA,hb ▸ hB'⟩
    · rintro ⟨hRad,p,hp,he,hf,hb⟩
      have hU : u ∈ O := ⟨hR₁.trans_le (hr.trans hRad),p,hp,he⟩
      obtain ⟨hA,hB⟩ := hRead u hU p he
      exact ⟨hU,hRad,hA.symm ▸ hf,hB.symm ▸ hb⟩
  rw [he]
  exact hComp r hr t

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_component_cartesian_window_package




