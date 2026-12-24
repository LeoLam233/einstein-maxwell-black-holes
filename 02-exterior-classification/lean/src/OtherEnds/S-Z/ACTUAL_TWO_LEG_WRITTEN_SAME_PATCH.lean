import TOD6_OTHER_END_ACTUAL_TIMELIKE_SUBARC_SAME_COVER
import TOD6_OTHER_END_ACTUAL_TWO_SHORTENED_ARCS_PATCH_CROSSING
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

/-- In two actual adjacent normal charts a shared pair of shortened
arcs supplies a true lifted visit to the original patch. This does
not flatten the two charts into one or identify nearby phases. -/
theorem other_end_two_actual_shortened_arcs_visit_same_physical_patch
    {a q b : actualPathClassCover o} (L : H.NormalLeg o a q) (R : H.NormalLeg o q b)
    (f g F G : ℝ → SpaceTimeModel)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, f t ∈ L.D.O ∧ ChartTimelike L.D.G L.D.V (f t) (g t))
    (hF : ∀ t ∈ Icc (0:ℝ) 1, F t ∈ R.D.O ∧ ChartTimelike R.D.G R.D.V (F t) (G t))
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hD : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F (G t) t)
    (join : L.D.lift (f 1) = R.D.lift (F 0))
    (P : Set (actualPathClassCover o)) (height : actualPathClassCover o → ℝ)
    (hh : Continuous height) (l r : ℝ) (hl : 0 < l) (hl' : l < 1) (hr : 0 < r) (hr' : r < 1)
    (hL : height (L.D.lift (f l)) < 0) (hR : 0 < height (R.D.lift (F r)))
    (hPL : ∀ t ∈ Icc l 1, height (L.D.lift (f t)) = 0 → L.D.lift (f t) ∈ P)
    (hPR : ∀ t ∈ Icc 0 r, height (R.D.lift (F t)) = 0 → R.D.lift (F t) ∈ P) :
    ∃ z ∈ P, H.coverStrict o (L.D.lift (f 0)) z ∧ H.coverStrict o z (R.D.lift (F 1)) := by
  have hc₀ : ContinuousOn (L.D.lift ∘ f) (Icc (0:ℝ) 1) :=
    L.D.cont.comp (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf t ht).1)
  have hc₁ : ContinuousOn (R.D.lift ∘ F) (Icc (0:ℝ) 1) :=
    R.D.cont.comp (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hF t ht).1)
  have hct := (hh.comp_continuousOn hc₀).mono (Icc_subset_Icc hl.le le_rfl)
  have hdt := (hh.comp_continuousOn hc₁).mono (Icc_subset_Icc le_rfl hr'.le)
  have hL' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (htu : t < u) :=
    L.other_end_actual_written_timelike_subarc_same_cover f g hf hd t u ht.1 hu.2 htu
  have hR' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (htu : t < u) :=
    R.other_end_actual_written_timelike_subarc_same_cover F G hF hD t u ht.1 hu.2 htu
  rcases other_end_two_shortened_arcs_share_actual_patch_crossing (H.coverStrict o)
    (fun h₁ h₂ => Relation.TransGen.trans h₁ h₂) l r hl hl' hr hr'
    (L.D.lift ∘ f) (R.D.lift ∘ F) height join hct hdt hL' hR' hL hR with
      ⟨t,ht,hz,h0,h1⟩ | ⟨t,ht,hz,h0,h1⟩
  · exact ⟨_,hPL t ht hz,h0,h1⟩
  · exact ⟨_,hPR t ht hz,h0,h1⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_two_actual_shortened_arcs_visit_same_physical_patch