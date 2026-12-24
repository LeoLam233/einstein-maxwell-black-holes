import C30RSeatSpin.OriginalPhysicalTheSameUnscaledADMFieldBookSuppliesAllNativeJetsOfTheClockFreeAmbientMetricR2
import C30RSeatSpin.OriginalPhysicalTheSameFourAxisAmbientWordErrorsPayItsTrueTwoFrechetJetsOnThePhysicalCompactRoom

/-! On the original physical launch chart, the ambient C² price used by
the fixed-alpha final graph follows from the one compact word-priced
book of the original metric, Killing vector and ADM potentials. The
source is the actual event writer and the same original normalization.
There is no auxiliary sharp conformal scale or independently bounded
graph metric. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 RestHarmonic Recovery C30RSeatEnds StationaryRicci ChartCovariance StationaryTransform
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false

local notation "X" => SpaceTimeModel
local notation "Book" => (OriginalSharpSpacetimeReadingIndex → ℝ)
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

private theorem actual_original_clock_free_book_gap_smooth (a : ℝ) :
    ContDiff ℝ ∞ (actualOriginalClockFreeBookGap a) := by
  unfold actualOriginalClockFreeBookGap
  exact contDiff_const.sub (contDiff_const.mul
    (the_original_physical_metric_row_and_norm_are_smooth_finite_functions_of_all_the_actual_stationary_and_metric_slots 0 0).1)

private theorem actual_original_clock_free_book_slots_smooth (a : ℝ) (i j : Ix4) :
    ContDiffOn ℝ ∞ (actualOriginalClockFreeBookMetricSlot a i j) {p | 0<actualOriginalClockFreeBookGap a p} := by
  let A : Set Book := {p | 0<actualOriginalClockFreeBookGap a p}
  have sc : ContDiff ℝ ∞ (fun p : Book=>a^2*originalSharpSpacetimeBookStationaryNorm p) :=
    contDiff_const.mul
      (the_original_physical_metric_row_and_norm_are_smooth_finite_functions_of_all_the_actual_stationary_and_metric_slots i j).1
  have sr (k : Ix4) : ContDiff ℝ ∞ (fun p : Book=>a*originalSharpSpacetimeBookStationaryRow p k) := by
    unfold originalSharpSpacetimeBookStationaryRow
    fun_prop
  have ds : ContDiff ℝ ∞ (fun p : Book=>
      ((1-a^2*originalSharpSpacetimeBookStationaryNorm p+
        (a*p (some (.inr (.inr 0))))^2+(a*p (some (.inr (.inr 1))))^2)/2)^2+
        (a^2*p (some (.inr (.inr 2)))/2)^2) := by
    change ContDiff ℝ ∞ (fun p : Book=>
      ((1-(fun q : Book=>a^2*originalSharpSpacetimeBookStationaryNorm q) p+
        (a*p (some (.inr (.inr 0))))^2+(a*p (some (.inr (.inr 1))))^2)/2)^2+
        (a^2*p (some (.inr (.inr 2)))/2)^2)
    fun_prop (disch:=assumption)
  have gs := (actual_original_clock_free_book_gap_smooth a).pow 2
  have c : ContDiffOn ℝ ∞ (fun p : Book=>(2-a^2*originalSharpSpacetimeBookStationaryNorm p)/
      (actualOriginalClockFreeBookGap a p)^2) A :=
    ((contDiff_const.sub sc).contDiffOn).div gs.contDiffOn
      (fun p hp=>(pow_pos (show 0<actualOriginalClockFreeBookGap a p from hp) _).ne')
  have slot : ContDiff ℝ ∞ (fun p : Book=>p (some (.inl (i,j)))) := contDiff_apply ℝ ℝ _
  exact ds.contDiffOn.mul (slot.contDiffOn.sub ((c.mul (sr i).contDiffOn).mul (sr j).contDiffOn))

set_option maxHeartbeats 5500000 in
theorem the_same_native_original_ADM_metric_velocity_and_potentials_pay_uniform_ambient_two_jets_after_the_actual_unchanged_rank_change
    {I : Type*} (D : RestActualOriginalPhysicalEndReceipt H τ)
    (K O : Set X) (Kc : IsCompact K) (Oo : IsOpen O) (KO : K⊆O)
    (ε : I→ℝ) (ε₀ : ∀n,0≤ε n) (ε₁ : ∀n,ε n≤1)
    (write : I→X→M) (t : I→X→X)
    (Tread : ∀n,∀z∈O,mfderiv NativeSpaceTimeModel STModel (write n) z (t n z)=H.T (write n z))
    (P₀ : X→Book) (C₀ : ContDiffOn ℝ ∞ P₀ O) :
    let α := D.a⁻¹
    let G := fun n=>restMassActualNativeSpacetimeTensorPull (write n) H.g
    let f := fun n z=>originalSharpSpacetimeReadingBook 0 (G n z) (t n z)
      (D.electric (write n z)) (D.magnetic (write n z)) (D.twist (write n z))
    let U := fun n z=>(1-knActualRawPhysicalMarkedErnst H D (write n z))/2
    let A := fun n=>actualOriginalEndClockFreeWrittenAmbient (G n) (fun z=>α • t n z) (U n)
    (∀n,ContDiffOn ℝ ∞ (f n) O) →
    OriginalSharpAnnularJetControl K ε f (fun _=>P₀) →
    (∀n,∀z∈O,0<actualOriginalClockFreeBookGap α (f n z)) →
    (∀z∈K,1/2≤actualOriginalClockFreeBookGap α (P₀ z)) →
    (∀n,∀z∈K,1/2≤actualOriginalClockFreeBookGap α (f n z)) →
    (∀n i j,ContDiffOn ℝ ∞ (fun z=>A n z i j) O) ∧
    ∃C≥0,∀n,∀z∈K,∀i j,let u:=fun w=>A n w i j;
      |u z|≤C ∧ ‖fderiv ℝ u z‖≤C ∧ ‖fderiv ℝ (fderiv ℝ u) z‖≤C := by
  classical
  intro α G f U A fs ctrl safe ref cand
  have E (n : I) (i j : Ix4) :
      EqOn (fun z=>A n z i j) (actualOriginalClockFreeBookMetricSlot α i j ∘ f n) O :=
    fun z hz=>(the_clock_free_ADM_book_slot_is_the_same_written_original_metric_and_no_extra_sharp_conformal_factor
      D (write n) (t n) z (Tread n z hz)).2 i j
  have At (n : I) (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>A n z i j) O := by
    have q := (actual_original_clock_free_book_slots_smooth α i j).comp (fs n) (safe n)
    exact q.congr (E n i j)
  obtain ⟨rooms,err⟩ := every_native_jet_of_the_same_clock_free_ADM_rank_metric_has_the_original_linear_error_on_the_true_positive_gap_end_room
    α K ε ε₀ (fun _=>O) (fun _=>Oo) (fun _=>KO) f (fun _=>P₀) fs (fun _=>C₀) ctrl
    (fun n z hz=>⟨cand n z hz,ref z hz⟩)
  choose W Wo KW WO smooth using rooms
  let V := O ∩ P₀ ⁻¹' {b : Book | 0<actualOriginalClockFreeBookGap α b}
  have Vo : IsOpen V :=
    C₀.continuousOn.isOpen_inter_preimage Oo (isOpen_lt continuous_const
      (actual_original_clock_free_book_gap_smooth α).continuous)
  have KV : K⊆V := fun z hz=>⟨KO hz,lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (ref z hz)⟩
  have B (i j : Ix4) : ∃B≥0,∀n,∀z∈K,let u:=actualOriginalClockFreeBookMetricSlot α i j ∘ f n;
      |u z|≤B ∧ ‖fderiv ℝ u z‖≤B ∧ ‖fderiv ℝ (fderiv ℝ u) z‖≤B := by
    exact the_same_compact_word_errors_and_the_true_limiting_field_pay_uniform_ambient_two_frechet_jets
      K Kc (fun n=>actualOriginalClockFreeBookMetricSlot α i j ∘ f n)
      (actualOriginalClockFreeBookMetricSlot α i j ∘ P₀) W Wo KW (fun n=>(smooth n i j).1)
      V Vo KV ((actual_original_clock_free_book_slots_smooth α i j).comp
        (C₀.mono inter_subset_left) (fun _ hz=>hz.2)) ε ε₁ (err i j)
  choose B Bn hp using B
  let C := ∑i : Ix4,∑j : Ix4,B i j
  have Cn : 0≤C := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>Bn i j))
  have BC (i j : Ix4) : B i j≤C :=
    (Finset.single_le_sum (f:=B i) (fun j _=>Bn i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f:=fun i : Ix4=>∑j : Ix4,B i j)
        (fun i _=>Finset.sum_nonneg (fun j _=>Bn i j)) (Finset.mem_univ i))
  refine ⟨At,C,Cn,?_⟩
  intro n z hz i j
  let a := fun w=>A n w i j
  let b := actualOriginalClockFreeBookMetricSlot α i j ∘ f n
  have e (x : X) (hx : x∈O) : a=ᶠ[𝓝 x]b := (Oo.eventually_mem hx).mono (fun _ hy=>E n i j hy)
  have e' : fderiv ℝ a=ᶠ[𝓝 z]fderiv ℝ b :=
    (Oo.eventually_mem (KO hz)).mono (fun x hx=>(e x hx).fderiv_eq)
  change |a z|≤C ∧ ‖fderiv ℝ a z‖≤C ∧ ‖fderiv ℝ (fderiv ℝ a) z‖≤C
  rw [(e z (KO hz)).eq_of_nhds,(e z (KO hz)).fderiv_eq,e'.fderiv_eq]
  exact ⟨(hp i j n z hz).1.trans (BC i j),(hp i j n z hz).2.1.trans (BC i j),(hp i j n z hz).2.2.trans (BC i j)⟩

#print axioms the_same_native_original_ADM_metric_velocity_and_potentials_pay_uniform_ambient_two_jets_after_the_actual_unchanged_rank_change
end
end EMClassification.Tod3.C30RSeatFlux
