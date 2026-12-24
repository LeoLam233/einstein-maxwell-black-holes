import C30RSeatSpin.OriginalPhysicalTheSamePositiveGapOriginalADMFieldBookSuppliesTheEntireAmbientTwoJetBudgetInItsTruePhysicalWriterR3

/-! The original degenerate launch writer already supplies the metric,
stationary velocity and all three true ADM primitive word estimates.
Their one finite book at the original zero Ernst parameter gives the
actual unchanged clock-free ambient tensor at each small physical
dilation. This statement exposes a common compact C² budget over all
such dilations without choosing a sequence of separate constants. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 RestHarmonic Recovery C30RSeatEnds StationaryRicci ChartCovariance StationaryTransform
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "Book" => (OriginalSharpSpacetimeReadingIndex→ℝ)
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

set_option maxHeartbeats 7200000 in
theorem the_actual_original_metric_velocity_and_three_ADM_word_prices_on_a_true_compact_room_give_all_small_dilations_one_physical_ambient_two_jet_estimate
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    (K O : Set E) (Kc : IsCompact K) (Oo : IsOpen O) (sub : K⊆O)
    (d : ℝ) (dp : 0<d)
    (X : ℝ→E→M) (t : ℝ→E→E) (G₀ : Cov2) (T₀ : E→E)
    (ref : Fin 3→E→ℝ)
    (read : ∀ε∈Ioo (0:ℝ) d,∀z∈O,mfderiv NativeSpaceTimeModel STModel (X ε) z (t ε z)=H.T (X ε z)) :
    let G := fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) H.g
    let p := fun (k : Fin 3) ε z=>originalSharpADMPotentialSlot k
      (D.electric (X ε z),D.magnetic (X ε z),D.twist (X ε z))
    let α := D.a⁻¹
    let U := fun ε z=>(1-knActualRawPhysicalMarkedErnst H D (X ε z))/2
    let A := fun ε=>actualOriginalEndClockFreeWrittenAmbient (G ε) (fun z=>α • t ε z) (U ε)
    (∀i j,OriginalPhysicalSharpJetOnRoom K O d (fun ε z=>G ε z i j) (fun z=>G₀ z i j)) →
    (∀i,OriginalPhysicalSharpJetOnRoom K O d (fun ε z=>t ε z i) (fun z=>T₀ z i)) →
    (∀k,OriginalPhysicalSharpJetOnRoom K O d (p k) (ref k)) →
    (∀z∈K,1/2≤actualOriginalClockFreeBookGap α (actualSharpEndBookOfTrace 0 G₀ T₀ ref z)) →
    (∀ε∈Ioo (0:ℝ) d,∀z∈O,1/2≤1+H.g (X ε z) (α • H.T (X ε z)) (α • H.T (X ε z))) →
    (∀ε∈Ioo (0:ℝ) (min d 1),∀i j,ContDiffOn ℝ ∞ (fun z=>A ε z i j) O) ∧
    ∃B≥0,∀ε∈Ioo (0:ℝ) (min d 1),∀z∈K,∀i j,let g:=fun w=>A ε w i j;
      |g z|≤B ∧ ‖fderiv ℝ g z‖≤B ∧ ‖fderiv ℝ (fderiv ℝ g) z‖≤B := by
  intro G p α U A g tprice potentials lGap q
  obtain ⟨wSmooth,hSmooth,prices⟩ :=
    each_exact_original_positive_dilation_and_closed_deformation_parameter_share_one_spatial_end_field_book_with_all_true_word_prices
      K O Oo sub d G G₀ t T₀ p ref g tprice potentials
  let I := ↥(Ioo (0:ℝ) (min d 1))
  let Dp := ↥(Ioo (0:ℝ) d)×↥(Icc (0:ℝ) 1)
  let embed : I→Dp := fun ε=>⟨⟨ε.val,⟨ε.property.1,ε.property.2.trans_le (min_le_left _ _)⟩⟩,
    ⟨0,⟨le_rfl,zero_le_one⟩⟩⟩
  let trace := actualSharpEndBookOfTrace 0 G₀ T₀ ref
  let core := fun n : I=>actualSharpEndBookOfSlots n.val 0 G t p
  let cut := fun n : I=>n.val
  have inD (n : I) : n.val∈Ioo (0:ℝ) d := (embed n).1.property
  have C₀ : ContDiffOn ℝ ∞ trace O := by
    let r : Dp := ⟨⟨d/2,⟨half_pos dp,half_lt_self dp⟩⟩,⟨0,⟨le_rfl,zero_le_one⟩⟩⟩
    exact hSmooth r
  have Cs (n : I) : ContDiffOn ℝ ∞ (core n) O := wSmooth (embed n)
  have ctrl : OriginalSharpAnnularJetControl K cut core (fun _=>trace) := by
    intro word
    obtain ⟨B,Bn,C,Cn,estimate⟩ := prices word
    exact ⟨B,Bn,C,Cn,fun n=>estimate (embed n)⟩
  have EqP (n : I) (z : E) :
      core n z=originalSharpSpacetimeReadingBook 0 (G n z) (t n z)
        (D.electric (X n z)) (D.magnetic (X n z)) (D.twist (X n z)) := rfl
  have gap (n : I) (z : E) (hz : z∈O) : 1/2≤actualOriginalClockFreeBookGap α (core n z) := by
    have eq := (the_clock_free_ADM_book_slot_is_the_same_written_original_metric_and_no_extra_sharp_conformal_factor
      D (X n) (t n) z (read n (inD n) z hz)).1
    rw [EqP n z,eq]
    exact q n (inD n) z hz
  obtain ⟨smooth,B,Bn,estimate⟩ :=
    the_same_native_original_ADM_metric_velocity_and_potentials_pay_uniform_ambient_two_jets_after_the_actual_unchanged_rank_change
      D K O Kc Oo sub cut (fun n=>n.property.1.le) (fun n=>n.property.2.le.trans (min_le_right _ _))
      (fun (n : I)=>X n) (fun n=>t n) (fun n z hz=>read n (inD n) z hz) trace C₀
      Cs ctrl (fun n z hz=>lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (gap n z hz))
      lGap (fun n z hz=>gap n z (sub hz))
  exact ⟨fun ε he i j=>smooth ⟨ε,he⟩ i j,B,Bn,fun ε he=>estimate ⟨ε,he⟩⟩

#print axioms the_actual_original_metric_velocity_and_three_ADM_word_prices_on_a_true_compact_room_give_all_small_dilations_one_physical_ambient_two_jet_estimate
end
end EMClassification.Tod3.C30RSeatFlux
