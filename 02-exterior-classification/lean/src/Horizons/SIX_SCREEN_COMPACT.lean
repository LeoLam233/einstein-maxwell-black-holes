import TOD6_HORIZON_COMPACT_SPATIAL_AXES

open Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- One common subsequence for the genuine axis and two screen
vectors in each spacetime frame. Packing them into the selector
prevents choosing unrelated source and target subsequences. -/
theorem horizon_six_screen_vectors_compact
    (hDim : Module.finrank ℝ E = 4)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (C : ℕ → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (p : Fin 4 → E) (q : ℕ → Fin 4 → E) (q₀ : Fin 4 → E)
    (hQ : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (q₀ i)))
    (hP : ∀ i j, B (p i) (p j) = if i=j then horizonLorentzFrameSign i else 0)
    (hFrame : ∀ᶠ n in atTop, ∀ i j, C n (q n i) (q n j) =
      if i=j then horizonLorentzFrameSign i else 0)
    (m u v M U V : ℕ → E)
    (hSource : ∀ᶠ n in atTop,
      B (p 0) (m n)=0 ∧ B (m n) (m n)=1 ∧ B (p 0) (u n)=0 ∧ B (u n) (u n)=1 ∧
      B (p 0) (v n)=0 ∧ B (v n) (v n)=1)
    (hTarget : ∀ᶠ n in atTop,
      C n (q n 0) (M n)=0 ∧ C n (M n) (M n)=1 ∧ C n (q n 0) (U n)=0 ∧
      C n (U n) (U n)=1 ∧ C n (q n 0) (V n)=0 ∧ C n (V n) (V n)=1) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧ ∃ m₀ u₀ v₀ M₀ U₀ V₀ : E,
      Tendsto (m ∘ σ) atTop (𝓝 m₀) ∧ Tendsto (u ∘ σ) atTop (𝓝 u₀) ∧
      Tendsto (v ∘ σ) atTop (𝓝 v₀) ∧ Tendsto (M ∘ σ) atTop (𝓝 M₀) ∧
      Tendsto (U ∘ σ) atTop (𝓝 U₀) ∧ Tendsto (V ∘ σ) atTop (𝓝 V₀) := by
  let G := fun n => (![B,B,B,C n,C n,C n,B,B] : Fin 8 → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
  let F := fun n => (![p,p,p,q n,q n,q n,p,p] : Fin 8 → Fin 4 → E)
  let F₀ := (![p,p,p,q₀,q₀,q₀,p,p] : Fin 8 → Fin 4 → E)
  let a := fun n => (![m n,u n,v n,M n,U n,V n,m n,m n] : Fin 8 → E)
  have hLim (i : Fin 8) (j : Fin 4) :
      Tendsto (fun n => F n i j) atTop (𝓝 (F₀ i j)) := by
    fin_cases i <;> first | exact tendsto_const_nhds | exact hQ j
  have hA : ∀ᶠ n in atTop, ∀ i,
      (∀ k l, G n i (F n i k) (F n i l) = if k=l then horizonLorentzFrameSign k else 0) ∧
      G n i (F n i 0) (a n i) = 0 ∧ G n i (a n i) (a n i) = 1 := by
    filter_upwards [hSource,hTarget,hFrame] with n hs ht hf i
    rcases hs with ⟨h1,h2,h3,h4,h5,h6⟩
    rcases ht with ⟨h7,h8,h9,h10,h11,h12⟩
    fin_cases i
    · exact ⟨hP,h1,h2⟩
    · exact ⟨hP,h3,h4⟩
    · exact ⟨hP,h5,h6⟩
    · exact ⟨hf,h7,h8⟩
    · exact ⟨hf,h9,h10⟩
    · exact ⟨hf,h11,h12⟩
    · exact ⟨hP,h1,h2⟩
    · exact ⟨hP,h1,h2⟩
  obtain ⟨l,σ,hσ,hl⟩ := horizon_compact_spatial_axes hDim G F F₀ a hLim hA
  exact ⟨σ,hσ,l 0,l 1,l 2,l 3,l 4,l 5,hl 0,hl 1,hl 2,hl 3,hl 4,hl 5⟩

end
end EMClassification
#print axioms EMClassification.horizon_six_screen_vectors_compact

