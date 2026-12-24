import TOD6_OTHER_END_ACTUAL_TWO_ALIGNED_LEGS_SCREEN_PATCH_R4
import TOD6_OTHER_END_ACTUAL_PATCH_TIME_JETS_STRADDLE_R4
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)} {o : H.outside}

/-- The actual signed height jets at the same physical meeting point
supply the whole two-window crossing geometry. Both windows may be
shrunk around the original point; the exactly visited slice stays fixed. -/
theorem other_end_actual_patch_geometry_from_two_physical_height_jets
    {a q b : actualPathClassCover o} (L : H.NormalLeg o a q) (R : H.NormalLeg o q b)
    (P : Set (actualPathClassCover o)) (height : actualPathClassCover o → ℝ)
    (hh : Continuous height) (h0 : height q = 0)
    (O U : Set SpaceTimeModel) (hO : IsOpen O) (hU : IsOpen U)
    (hLo : L.path 1 ∈ O) (hRu : R.path 0 ∈ U)
    (hPL : ∀ z ∈ O, height (L.D.lift z) = 0 → L.D.lift z ∈ P)
    (hPR : ∀ z ∈ U, height (R.D.lift z) = 0 → R.D.lift z ∈ P)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hL : HasDerivAt (height ∘ L.D.lift ∘ L.path) s 1)
    (hR : HasDerivAt (height ∘ R.D.lift ∘ R.path) t 0) :
    Nonempty (OtherEndMarkedPatchGeometry L R P) := by
  have hOne : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hZero : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hL₀ : (height ∘ L.D.lift ∘ L.path) 1 = 0 := by
    change height (L.lifted 1) = 0
    rw [L.lifted_one,h0]
  have hR₀ : (height ∘ R.D.lift ∘ R.path) 0 = 0 := by
    change height (R.lifted 0) = 0
    rw [R.lifted_zero,h0]
  have hLne : ∀ᶠ t in 𝓝 (1:ℝ), L.path t ∈ O ∩ L.D.O :=
    (L.arc_true.position_jet hOne).continuousAt.eventually
      ((hO.inter L.D.openO).eventually_mem ⟨hLo,(L.arc_true 1 hOne).1⟩)
  have hRne : ∀ᶠ t in 𝓝 (0:ℝ), R.path t ∈ U ∩ R.D.O :=
    (R.arc_true.position_jet hZero).continuousAt.eventually
      ((hU.inter R.D.openO).eventually_mem ⟨hRu,(R.arc_true 0 hZero).1⟩)
  obtain ⟨l,r,hl,hl',hr,hr',hNeg,hPos,hOL,hOR⟩ :=
    other_end_actual_positive_time_jet_produces_two_straddling_parameters
      _ _ s t hs ht hL hR hL₀ hR₀ _ _ hLne hRne
  exact ⟨⟨O,U,hO,hU,height,hh,l,r,hl,hl',hr,hr',hOL,hOR,hNeg,hPos,hPL,hPR⟩⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_patch_geometry_from_two_physical_height_jets