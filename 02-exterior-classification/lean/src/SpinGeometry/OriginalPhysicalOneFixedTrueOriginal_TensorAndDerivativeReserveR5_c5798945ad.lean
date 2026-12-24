import C30RTod5OneFixedOriginalRetainedRimComparisonClockExtendsToEveryPhysicalFillWithoutChangingItsNativeGermOnTheWholeBuffer
import C30RSeatSpin.OriginalPhysicalTheLiteralTrueRetainedTensorGermPreservesEveryMeasuredDerivativeOfTheFixedClockReserve

/-! Extend only a single fixed physical comparison height on each
new cut double. The positive open page, the written tensor and the
entire weighted jet reserve are left literally unchanged where the
cofinal argument uses them. There is no common global atlas of the
different compact doubles. -/

namespace EMClassification.Tod4
open Set Filter Function
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

/-- A new actual filling extends the same fixed retained reference
height on an open neighborhood of the image of every point of the
original compact block. Its clock outside that neighborhood is not
identified with any coordinate of the old page. -/
theorem c30rTod2_the_same_fixed_physical_height_pads_smoothly_on_each_actual_retained_positive_page
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace SpaceModel X] [ChartedSpace SpaceModel Y]
    [IsManifold CutModel ∞ X] [IsManifold CutModel ∞ Y]
    (P : OpenPartialHomeomorph X Y) (Pi : ContMDiffOn CutModel CutModel ∞ P.symm P.target)
    (K V : Set X) (Kc : IsCompact K) (Vo : IsOpen V) (KV : K⊆V) (VP : V⊆P.source)
    (w : X→ℝ) (ws : ContMDiffOn CutModel RModel ∞ w V) :
    ∃ b : Y→ℝ,ContMDiff CutModel RModel ∞ b ∧
      ∀ q∈K,b =ᶠ[𝓝 (P q)] w ∘ P.symm := by
  let O := P.target∩P.symm ⁻¹' V
  let L := P '' K
  have Oo : IsOpen O := P.continuousOn_symm.isOpen_inter_preimage P.open_target Vo
  have Lc : IsClosed L := (Kc.image_of_continuousOn
    (P.continuousOn.mono (KV.trans VP))).isClosed
  have LO : L⊆O := by
    rintro y ⟨q,Q,rfl⟩
    have qP := VP (KV Q)
    exact ⟨P.map_source qP,show P.symm (P q)∈V by rw [P.left_inv qP]; exact KV Q⟩
  have F : ContMDiffOn CutModel RModel ∞ (w∘P.symm) O :=
    ws.comp (Pi.mono inter_subset_left) (fun y Y=>Y.2)
  obtain ⟨b,B,near,_⟩ :=
    c30rTod5_a_fixed_old_rim_observer_height_keeps_its_entire_true_native_germ_while_becoming_one_smooth_clock_on_the_actual_filling
      O L Oo Lc LO (w∘P.symm) F
  exact ⟨b,B,fun q Q=>near (P q) ⟨q,Q,rfl⟩⟩

/-- The actual matching native charts identify the written reference
clock on a true open neighborhood of the retained point. Thus the
same weighted reserve and physical observer transport simultaneously
at all times, with no need to bound a transition coefficient for
the differing filled manifolds. -/
theorem c30rTod2_the_actual_positive_page_and_its_padded_comparison_clock_keep_one_literal_written_reserve_at_every_true_height
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (P : OpenPartialHomeomorph X Y)
    (E : OpenPartialHomeomorph X SpaceModel) (J : OpenPartialHomeomorph Y SpaceModel)
    (V : Set X) (Vo : IsOpen V) (VP : V⊆P.source) (q : X) (qV : q∈V) (qE : q∈E.source)
    (G G' : Cov2) (w : X→ℝ) (b : Y→ℝ) (c : ℝ)
    (near : b =ᶠ[𝓝 (P q)] w∘P.symm)
    (same : ∀ y∈V, y∈E.source→
      P y∈J.source ∧ J (P y)=E y ∧
      ∀ t : ℝ,G' (actualAxisRepack.symm (t,E y))=G (actualAxisRepack.symm (t,E y))) :
    ∃ W : Set SpaceModel,IsOpen W ∧ E q∈W ∧ W⊆E.target ∧ W⊆J.target ∧
    EqOn (b∘J.symm) (w∘E.symm) W ∧
    ∀ y∈W,∀ (t a d C L : ℝ),
      let z := actualAxisRepack.symm (t,y)
      let θ := c30rTod5TrueComparisonClock (w∘E.symm) c
      let θ' := c30rTod5TrueComparisonClock (b∘J.symm) c
      C30RLead14OriginalWeightedReserve G θ z a d C L →
      C30RLead14OriginalWeightedReserve G' θ' z a d C L ∧
      graphActualTemporalObserver G' θ' z=graphActualTemporalObserver G θ z := by
  have N : {y : Y | b y=(w∘P.symm) y}∈𝓝 (P q) := near
  obtain ⟨U,UN,Uo,qu⟩ := mem_nhds_iff.mp N
  let B := E.target∩E.symm ⁻¹' V
  let C₀ := J.target∩J.symm ⁻¹' U
  let W := B∩C₀
  have Bo : IsOpen B := E.continuousOn_symm.isOpen_inter_preimage E.open_target Vo
  have Co : IsOpen C₀ := J.continuousOn_symm.isOpen_inter_preimage J.open_target Uo
  have Wo : IsOpen W := Bo.inter Co
  have X : E q∈W := by
    have H := same q qV qE
    refine ⟨⟨E.map_source qE,?_⟩,?_⟩
    · change E.symm (E q)∈V
      rwa [E.left_inv qE]
    · change E q∈J.target∩J.symm ⁻¹' U
      rw [←H.2.1]
      exact ⟨J.map_source H.1,show J.symm (J (P q))∈U by rwa [J.left_inv H.1]⟩
  have sameNativeReads (y : SpaceModel) (Y : y∈W) :
      P (E.symm y)∈J.source ∧ J (P (E.symm y))=y ∧
      ∀ t : ℝ,G' (actualAxisRepack.symm (t,y))=G (actualAxisRepack.symm (t,y)) := by
    have r := same (E.symm y) Y.1.2 (E.map_target Y.1.1)
    rwa [E.right_inv Y.1.1] at r
  have cw : EqOn (b∘J.symm) (w∘E.symm) W := by
    intro y Y
    have m := sameNativeReads y Y
    have j : J.symm y=P (E.symm y) := (congrArg (fun v : SpaceModel=>J.symm v) m.2.1.symm).trans (J.left_inv m.1)
    have n := UN Y.2.2
    change b (J.symm y)=w (P.symm (J.symm y)) at n
    change b (J.symm y)=w (E.symm y)
    rw [j,P.left_inv (VP Y.1.2)] at n
    rw [j]
    exact n
  refine ⟨W,Wo,X,(fun y Y=>Y.1.1),(fun y Y=>Y.2.1),cw,?_⟩
  intro y Y t a d C L z θ θ' price
  let U₄ := (fun z : SpaceTimeModel=>(actualAxisRepack z).2) ⁻¹' W
  have Uo₄ : IsOpen U₄ := Wo.preimage (continuous_snd.comp actualAxisRepack.continuous)
  have Z : z∈U₄ := by
    change (actualAxisRepack (actualAxisRepack.symm (t,y))).2∈W
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  have met : EqOn G' G U₄ := by
    intro x Q
    have e := (sameNativeReads (actualAxisRepack x).2 Q).2.2 (actualAxisRepack x).1
    change G' (actualAxisRepack.symm (actualAxisRepack x))=
      G (actualAxisRepack.symm (actualAxisRepack x)) at e
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using e
  have cl : EqOn θ' θ U₄ := by
    intro x Q
    change axisRead 0 x-(b∘J.symm) (actualAxisRepack x).2+c=
      axisRead 0 x-(w∘E.symm) (actualAxisRepack x).2+c
    rw [cw Q]
  exact c30rTod2_the_actual_retained_open_metric_and_scalar_clock_germs_preserve_every_same_written_weighted_reserve_and_observer
    U₄ Uo₄ z Z G G' θ θ' met cl a d C L price

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_same_fixed_physical_height_pads_smoothly_on_each_actual_retained_positive_page
#print axioms EMClassification.Tod4.c30rTod2_the_actual_positive_page_and_its_padded_comparison_clock_keep_one_literal_written_reserve_at_every_true_height
