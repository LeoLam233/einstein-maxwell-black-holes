import TOD4_TOD5_S1_ACTUAL_ROUGH_TURN_OPPOSITE_EQUAL_CLOCK_CHORD_ENDPOINTS_R4

open Set Filter Function Metric
open scoped Topology RealInnerProductSpace
namespace EMClassification.Tod4
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A real clock defined by an original coordinate chart need only
be continuous on its actual small return interval. The clamp is
the identity there; it changes no sampled time or sheet contact. -/
theorem actualS1_same_rough_corner_clock_endpoints_only_need_true_local_continuity
    (u v : E) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (lo hi f : E→ℝ) (lo0 : lo 0=0) (hi0 : hi 0=0)
    (LD : HasFDerivAt lo (innerSL ℝ v) (0:E)) (HD : HasFDerivAt hi (innerSL ℝ u) (0:E))
    (σ : ℝ→E) (τ : ℝ→ℝ) (a : ℝ) (σa : σ a=0) (τa : τ a=0)
    (σC : ContinuousAt σ a) (τC : ∃ ρ>0,ContinuousOn τ (ball a ρ))
    (pos : ∀ᶠ s in 𝓝[>] a,0<τ s ∧ f (σ s)=τ s ∧ hi (σ s)=τ s)
    (neg : ∀ᶠ s in 𝓝[<] a,τ s<0 ∧ f (σ s)=τ s ∧ lo (σ s)=τ s)
    (price : ∀ δ>0,∀ᶠ s in 𝓝 a,‖σ s‖≤(1+δ)*|τ s|) :
    ∀ η>0,∀ R>0,∃ t∈Ioo (0:ℝ) R,∃ p q : E,
      p∈ball 0 R ∧ q∈ball 0 R ∧ f p=t ∧ f q= -t ∧
      ‖p-t • u‖≤η*t ∧ ‖q-t • (-v)‖≤η*t := by
  obtain ⟨r,r0,C⟩ := τC
  let l := a-r/2
  let h := a+r/2
  have la : l<a := by dsimp only [l]; linarith only [r0]
  have ah : a<h := by dsimp only [h]; linarith only [r0]
  let clamp (s : ℝ) := max l (min h s)
  have cc : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have bound (s : ℝ) : clamp s∈Icc l h :=
    ⟨le_max_left _ _,max_le (la.le.trans ah.le) (min_le_left _ _)⟩
  have clip : MapsTo clamp (univ : Set ℝ) (ball a r) := by
    intro s _
    have X := bound s
    rw [mem_ball,Real.dist_eq,abs_lt]
    dsimp only [l,h] at X
    constructor <;> linarith only [X.1,X.2,r0]
  let τ' := τ ∘ clamp
  have C' : Continuous τ' := continuousOn_univ.mp (C.comp cc.continuousOn clip)
  have place (s : ℝ) (S : s∈Icc l h) : τ' s=τ s := by
    change τ (max l (min h s))=τ s
    simp only [min_eq_right S.2,max_eq_right S.1]
  have ea : τ' a=0 := (place a ⟨la.le,ah.le⟩).trans τa
  have ext : τ'=ᶠ[𝓝 a]τ :=
    (show ∀ᶠ s in 𝓝 a,s∈Ioo l h from isOpen_Ioo.mem_nhds ⟨la,ah⟩).mono
      (fun s S=>place s (Ioo_subset_Icc_self S))
  have P : ∀ᶠ s in 𝓝[>] a,0<τ' s ∧ f (σ s)=τ' s ∧ hi (σ s)=τ' s := by
    filter_upwards [pos,ext.filter_mono nhdsWithin_le_nhds] with s S Y
    rwa [Y]
  have N : ∀ᶠ s in 𝓝[<] a,τ' s<0 ∧ f (σ s)=τ' s ∧ lo (σ s)=τ' s := by
    filter_upwards [neg,ext.filter_mono nhdsWithin_le_nhds] with s S Y
    rwa [Y]
  have D (δ : ℝ) (δ0 : 0<δ) : ∀ᶠ s in 𝓝 a,‖σ s‖≤(1+δ)*|τ' s| := by
    filter_upwards [price δ δ0,ext] with s S Y
    rwa [Y]
  exact actualS1_rough_two_sheet_turn_has_same_opposite_clock_chord_endpoints u v hu hv lo hi f lo0 hi0 LD HD
    σ τ' a σa ea σC C' P N D

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_rough_corner_clock_endpoints_only_need_true_local_continuity

