import NULL_AREA_ACTUAL_GRAPH_BOX_OPEN_R3
import NULL_AREA_ACTUAL_VERTICAL_READ_R2
import NULL_AREA_GRAPH_EXTENSION_BOUNDED

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- A single actual, open, future-unit affine graph box. Its bounded
global height agrees on the physical base with the original true
past graph and has the correct frontier and future direction. -/
theorem nullArea_actual_oriented_graphBox
    (g : MetricField M) (hg : SmoothTwoTensor g) (hL : LorentzSignature g)
    (V : (x : M) → TVec x) (hVc : ContinuousDirection V)
    (hV : ∀ x, g x (V x) (V x) < 0) {Q : Set M} (hQ : IsOpen Q)
    (hpast : ∀ {x y : M}, y ∈ Q → Chronological g V x y → x ∈ Q)
    {p : M} (hp : p ∈ frontier Q) :
    let e := extChartAt STModel p
    let z₀ := e p
    ∃ L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel, ∃ r > 0, ∃ d > 0, ∃ K : NNReal,
      ∃ b : SpaceModel → ℝ, LipschitzWith K b ∧ (∀ y, b y ∈ Icc (-d) d) ∧
      let F := L.toHomeomorph.trans (Homeomorph.addLeft z₀)
      let J := fluxBoxFrame 1 (by norm_num)
      let X := e.symm ∘ F
      let Y := Metric.ball (0 : SpaceModel) r
      let B := Ioo (-d) d ×ˢ Y
      let O := (X ∘ J) '' B
      IsOpen O ∧ p ∈ O ∧ MapsTo (F ∘ J) B e.target ∧
      InjOn (X ∘ J) B ∧
      (∀ y ∈ B, X (J y) ∈ Q ↔ y.1 < b y.2) ∧
      (∀ y ∈ B, X (J y) ∈ frontier Q ↔ y.1 = b y.2) ∧
      (∀ y ∈ B, FutureTimelike g V (X (J y)) (chartBackward p (X (J y)) (L (eAxis 0)))) := by
  let e := extChartAt STModel p
  let z₀ := e p
  obtain ⟨L,η,hη,r,hr,d,hd,K,hMap,hVt,hInj,b,hb,hBd,hPast,hFr⟩ :=
    nullFlux_actual_past_graph_with_chart g hg hL V hVc hV hQ hpast hp
  let J := fluxBoxFrame 1 (by norm_num)
  let J' := fluxBoxFrame η hη
  let P := nullFluxBoxLinear L η hη
  let F := P.toHomeomorph.trans (Homeomorph.addLeft z₀)
  let X := e.symm ∘ F
  let Y := Metric.ball (0 : SpaceModel) r
  let B := Ioo (-d) d ×ˢ Y
  let Φ := chronologyActualFramePoint p L z₀ ∘ J'
  obtain ⟨β,hβ,hβd,hβEq,_⟩ := nullArea_graph_extension_bounded (neg_le_self hd.le) hb hBd
  have hAffine (y : ℝ × SpaceModel) : F (J y) = z₀+L.symm (J' y) :=
    congrArg (fun z => z₀+z) (nullFluxBoxLinear_apply_frame L η hη y)
  have hΦ : X ∘ J = Φ := funext fun y => congrArg e.symm (hAffine y)
  have hsub : B ⊆ Icc (-d) d ×ˢ Y := fun _ h => ⟨Ioo_subset_Icc_self h.1,h.2⟩
  have hMap' : MapsTo (F ∘ J) B e.target := by
    intro y hy
    change F (J y) ∈ _
    rw [hAffine]
    exact hMap (hsub hy)
  have hB : IsOpen B := isOpen_Ioo.prod isOpen_ball
  have h0 : ((0,0) : ℝ × SpaceModel) ∈ B :=
    ⟨⟨neg_lt_zero.mpr hd,hd⟩,Metric.mem_ball_self hr⟩
  refine ⟨P,r,hr,d,hd,K,β,hβ,hβd,?_,?_,hMap',?_,?_,?_,?_⟩
  · change IsOpen ((X ∘ J) '' B)
    rw [hΦ]
    exact nullArea_actualGraphBox_isOpen_image p L z₀ η hη hB (hMap.mono_left hsub)
  · change p ∈ (X ∘ J) '' B
    rw [hΦ]
    exact ⟨_,h0,nullArea_actualGraphBox_center p L η hη⟩
  · change InjOn (X ∘ J) B
    rw [hΦ]
    exact hInj.mono hsub
  · intro y hy
    change (X ∘ J) y ∈ Q ↔ _
    rw [hΦ, hβEq ⟨y.2,hy.2⟩]
    exact hPast ⟨y.2,hy.2⟩ y.1 hy.1
  · intro y hy
    change (X ∘ J) y ∈ frontier Q ↔ _
    rw [hΦ, hβEq ⟨y.2,hy.2⟩]
    exact hFr ⟨y.2,hy.2⟩ y.1 hy.1
  · intro y hy
    change FutureTimelike g V ((X ∘ J) y) (chartBackward p ((X ∘ J) y) (P (eAxis 0)))
    rw [hΦ]
    exact nullArea_actual_box_vertical_read g V p L z₀ η hη y (hMap (hsub hy))
      (hVt y (hsub hy)).1 (hVt y (hsub hy)).2

end
end EMClassification
#print axioms EMClassification.nullArea_actual_oriented_graphBox
