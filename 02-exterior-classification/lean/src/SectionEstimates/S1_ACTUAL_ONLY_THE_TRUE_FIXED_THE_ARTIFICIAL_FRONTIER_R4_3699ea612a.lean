import TOD4_TOD5_S1_ACTUAL_THE_SAME_SIGNED_GAMMA_RIMS_EXCLUDE_NEW_DOC_ZEROS_ON_THE_ENTIRE_TRUE_VERTICAL_BAND

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology ContDiff Manifold
noncomputable section

private theorem actualS1_closed_new_cut_limits_recover_the_exact_original_clock_in_their_visible_room
    {X : Type*} [TopologicalSpace X] (U : Set X) (φ : ℝ×X→X) (r : ℝ)
    (T : ActualS1ShortLocalFlowData U φ r) (τ : X→ℝ)
    (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r T))) (P F E : Set X)
    (W : ActualS1ShortClosedWeakRoom U φ r T τ id D P F E) (z : U)
    (y : Quotient (actualS1ShortLocalFlowSetoid U φ r T))
    (h : Quotient.mk (actualS1ShortLocalFlowSetoid U φ r T) z=y) (Y : y∈W.O) (J : τ z.val∈W.J) :
    W.f (τ z.val) y=z.val := by
  let p := Quotient.mk (actualS1ShortLocalFlowSetoid U φ r T)
  obtain ⟨rB,pB⟩ := W.repr y Y
  let b : U := ⟨W.f W.a y,rB⟩
  obtain ⟨rW,tw,dt,move⟩ := W.motion y Y (τ z.val) J
  let w : U := ⟨W.f (τ z.val) y,rW⟩
  have rel : p b=p w := Quotient.sound
    (show (actualS1ShortLocalFlowSetoid U φ r T).r b w from ⟨τ z.val-W.a,dt,move⟩)
  have H := actualS1_true_short_class_and_clock_separate_the_labelled_source U φ r T τ clk
    (Prod.ext (rel.symm.trans (pB.trans h.symm)) tw)
  exact congrArg Subtype.val H

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 21000000 in
/-- In a true labelled closed band, a limit of exterior cut events
satisfies both *closed* original height inequalities on its own
selected side. Thus neither strictly displaced artificial sign can
occur even among the finite separated cut labels, including at a
collapsed gap. This step uses continuation of the genuine old two
boundary functions, not ambient identification of equal projections. -/
theorem ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_no_true_new_cut_limit_reaches_either_strictly_displaced_original_artificial_rim
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val} {C : Set (ActualS1OriginalLabel H)}
    (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) :
    let G := B.catalogue.data.core
    let T := actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T
    let p : G.U→Quotient T := Quotient.mk T
    let E := (Subtype.val : G.Q→M) ⁻¹' G.D₀
    let D := p '' (Subtype.val ⁻¹' E)
    let τ := B.catalogue.data.τ
    let Y : Set (Quotient T) := G.W∩closure D
    let old := fun y : Y=>τ (G.Γ y).val
    ∀ K : Set (Quotient T),IsCompact K→K⊆G.W→
      ∃ δ>0,∀ {X : Type*} [TopologicalSpace X] (f : X→G.U) (β : X→Y)
        (_Bc : Continuous β) (_Tc : Continuous (τ∘Subtype.val∘f))
        (_read : ∀ w,p (f w)=(β w).val) (s : Set X)
        (_inside : ∀ w∈s,(f w).val∈E)
        (z : X),z∈closure s→(β z).val∈K→
        |τ (f z).val-old (β z)|≤δ→
        let y := β z
        (∀ l : G.labels,G.i l=G.Γ y→l.val∈actualS1OriginalLabelledOldSideBand H x.val sides.past→
          τ (f z).val≤old y)∧
        (∀ l : G.labels,G.i l=G.Γ y→l.val∈actualS1OriginalLabelledOldSideBand H x.val sides.future→
          old y≤τ (f z).val) := by
  classical
  intro G T p E D τ Y old K KC KW
  obtain ⟨δ,Dp,rooms⟩ :=
    B.actual_the_same_compact_gamma_band_reads_its_original_DOC_signs_and_each_true_native_inverse K KC KW
  refine ⟨δ,Dp,?_⟩
  intro X XT f β Bc Tc read s inside z hz zK fit y
  obtain ⟨e,W,N,R,NO,yN,NW,WE,hOld,_,atQ⟩ := rooms y zK
  have yW := NW yN
  obtain ⟨QZ,_,_,_,_,_,_,_⟩ := atQ (f z) (read z) fit
  have Tz : τ (f z).val∈W.J := QZ.1
  have ξz : e y.val∈R.Z := QZ.2
  let q (w : X) := (β w).val
  let t (w : X) := τ (f w).val
  let v (w : X) := e (q w)
  have qC : Continuous q := continuous_subtype_val.comp Bc
  have tC : Continuous t := Tc
  have qz : ContinuousAt q z := qC.continuousAt
  have tz : ContinuousAt t z := tC.continuousAt
  have e0 : ContinuousAt e (q z) :=
    e.continuousOn.continuousAt (e.open_source.mem_nhds (WE yW))
  have eC : ContinuousAt v z := ContinuousAt.comp (f:=q) e0 qz
  have l0 : ContinuousAt R.lo (v z) := R.lo_smooth.continuousOn.continuousAt (R.Zo.mem_nhds ξz)
  have h0 : ContinuousAt R.hi (v z) := R.hi_smooth.continuousOn.continuousAt (R.Zo.mem_nhds ξz)
  have lc : ContinuousAt (R.lo∘v) z := ContinuousAt.comp (f:=v) l0 eC
  have hc : ContinuousAt (R.hi∘v) z := ContinuousAt.comp (f:=v) h0 eC
  let _ : (𝓝[s] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  have atN : ∀ᶠ w in 𝓝[s] z,q w∈N := (qz.tendsto.eventually (NO.eventually_mem yN)).filter_mono nhdsWithin_le_nhds
  have atT : ∀ᶠ w in 𝓝[s] z,t w∈W.J := (tz.tendsto.eventually (W.Jo.eventually_mem Tz)).filter_mono nhdsWithin_le_nhds
  have within : ∀ᶠ w in 𝓝[s] z,R.lo (v w)≤t w∧t w≤R.hi (v w) := by
    filter_upwards [atN,atT,(self_mem_nhdsWithin : s∈𝓝[s] z)] with w Wn Wt Ws
    have wO := NW Wn
    have Fw := actualS1_closed_new_cut_limits_recover_the_exact_original_clock_in_their_visible_room
      G.U G.φ G.r G.T τ B.catalogue.data.τ_read D _ _ E W (f w) (q w) (read w) wO Wt
    have wD : q w∈D := ⟨f w,inside w Ws,read w⟩
    have loc := ((W.positive (q w) ⟨wD,wO⟩).2.1 (t w) Wt).mpr (Fw.symm ▸ inside w Ws)
    have e' := R.ends (q w)
    rw [e'.1,e'.2] at loc
    exact ⟨loc.1.le,loc.2.le⟩
  have lo : R.lo (e y.val)≤τ (f z).val :=
    le_of_tendsto_of_tendsto (lc.tendsto.mono_left nhdsWithin_le_nhds)
      (tz.tendsto.mono_left nhdsWithin_le_nhds) (within.mono (fun _ W=>W.1))
  have hi : τ (f z).val≤R.hi (e y.val) :=
    le_of_tendsto_of_tendsto (tz.tendsto.mono_left nhdsWithin_le_nhds)
      (hc.tendsto.mono_left nhdsWithin_le_nhds) (within.mono (fun _ W=>W.2))
  have oldW : old y=W.h y.val := hOld y yN
  have room : y.val∈closure D∩W.O := ⟨y.property.2,yW⟩
  have re : τ (W.γ y.val).val=W.h y.val := by
    rw [(W.contact _ room).1]
    exact (W.motion _ yW _ (R.heightInClock _ room)).2.1
  have same : G.Γ y=W.γ y.val :=
    actualS1_true_short_class_and_clock_separate_the_labelled_source
      G.U G.φ G.r G.T τ B.catalogue.data.τ_read
      (Prod.ext ((G.Γp y).trans (W.contact _ room).2.symm) (oldW.trans re.symm))
  refine ⟨?_,?_⟩
  · intro l E₀ past
    have top := (B.actual_the_full_closed_rim_uses_its_own_native_height_as_the_correct_endpoint_even_at_the_natural_edge
      y e W R yW (WE yW) same l E₀).1 past
    rwa [oldW,top,(R.ends y.val).2]
  · intro l E₀ fut
    have bottom := (B.actual_the_full_closed_rim_uses_its_own_native_height_as_the_correct_endpoint_even_at_the_natural_edge
      y e W R yW (WE yW) same l E₀).2 fut
    rwa [oldW,bottom,(R.ends y.val).1]

end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_no_true_new_cut_limit_reaches_either_strictly_displaced_original_artificial_rim
