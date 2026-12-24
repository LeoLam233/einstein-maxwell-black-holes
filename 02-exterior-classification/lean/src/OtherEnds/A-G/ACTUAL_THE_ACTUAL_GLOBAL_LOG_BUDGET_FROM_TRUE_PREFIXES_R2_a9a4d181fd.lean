import TOD6_OTHER_END_ACTUAL_TRUE_BOUNDED_TIME_PREFIX_RADIAL_BOUNDS_READ_BACK_ITS_INITIAL_POINT
import TOD6_OTHER_END_ACTUAL_THE_SAME_ORIGINAL_LABEL_GAP_IS_POSITIVE_AND_PAYS_ITS_LOG_AF_PRICE_ON_EVERY_TRUE_PREFIX
import TOD6_OTHER_END_ACTUAL_REAL_RADIAL_GROWTH_DOMINATES_THE_TRUE_AF_LOG_PRICE_ON_EACH_FINITE_ARC
import TOD6_OTHER_END_ACTUAL_ONLY_MATCHED_REAL_ESCAPE_PREFIXES_CONTRADICT_ORIGINAL_COALESCENCE_R2
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- Uniform physical angle coalescence on a cofinal original marked
component is impossible: choose a single genuine corner, generate
arbitrarily long actual prefixes from it, and integrate the logarithm
of the original common gap with its finite radial cost. -/
theorem ClassificationInput.other_end_actual_original_cofinal_corners_and_physical_uniform_coalescence_are_incompatible_from_indefinite_true_prefixes
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ : H.outside) (s : ℝ) (hs : s=1 ∨ s= -1)
    (hCof : ∀ a : ℝ, ∃ c : OtherEndOriginalComponentCornerState (H.arbitraryOriginalKIDEnd E) x₀ s, a<‖c.x‖)
    (hClose : ∀ ε>0, ∃ b : ℝ, ∀ c : OtherEndOriginalComponentCornerState (H.arbitraryOriginalKIDEnd E) x₀ s,
      b<‖c.x‖ → H.g (E.ι c.x) (mfderiv CutModel STModel E.ι c.x (c.v-c.w))
        (mfderiv CutModel STModel E.ι c.x (c.v-c.w)) < ε^2)
    (hIndef : let Q := H.arbitraryOriginalKIDEnd E
      ∃ r ≥ Q.selectedEnd.R₀, ∀ A b₀ : ℝ, r≤A →
        (∀ D : OtherEndOriginalCornerSheetRoom Q x₀ s, b₀<‖D.c.x‖ →
          Q.raw.otherEndActualCutBilinear Q.selectedEnd D.c.x (D.c.v-D.c.w) (D.c.v-D.c.w)<1) →
        ∀ B₀ : OtherEndOriginalCornerSheetRoom Q x₀ s, max A b₀<‖B₀.c.x‖ →
        ∀ T : ℝ, ∃ b>T, ∃ l, OtherEndMarkedCornerPrefix Q x₀ s A B₀.c.x B₀.c.l b l) : False := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let Q := H.arbitraryOriginalKIDEnd E
  obtain ⟨a,ha,hLong⟩ := hIndef
  obtain ⟨e,_,C,hC,hGap⟩ := Q.other_end_actual_one_original_gap_has_its_physical_value_and_log_price_on_true_arcs
  obtain ⟨v,_,hGrowth⟩ := Q.other_end_actual_true_prefix_has_all_time_radial_bounds
  obtain ⟨f,_,hSheet⟩ := Q.other_end_actual_chosen_component_corner_has_one_signed_sheet_and_eigenrow_room s hs
  obtain ⟨b₀,hSm⟩ := hClose 1 (by norm_num)
  have hRoomSm (D : OtherEndOriginalCornerSheetRoom Q x₀ s) (hx : b₀<‖D.c.x‖) :
      Q.raw.otherEndActualCutBilinear Q.selectedEnd D.c.x (D.c.v-D.c.w) (D.c.v-D.c.w)<1 := by
    rw [Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric]
    change H.g (E.ι D.c.x) (mfderiv CutModel STModel E.ι D.c.x (D.c.v-D.c.w))
      (mfderiv CutModel STModel E.ι D.c.x (D.c.v-D.c.w)) < 1
    exact (hSm D.c hx).trans_eq (one_pow 2)
  let A := max (max a e) (max v f)
  have ha' : a≤A := (le_max_left _ _).trans (le_max_left _ _)
  have he' : e≤A := (le_max_right _ _).trans (le_max_left _ _)
  have hv' : v≤A := (le_max_left _ _).trans (le_max_right _ _)
  have hf' : f≤A := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨c₀,hX₀⟩ := hCof (max A b₀)
  obtain ⟨B₀,hBx,_⟩ := hSheet c₀.x ((hf'.trans (le_max_left _ _)).trans_lt hX₀) x₀ c₀.l
    c₀.marked c₀.outside_boundary c₀.in_component_closure c₀.future c₀.past
  have hX : max A b₀<‖B₀.c.x‖ := hBx.symm ▸ hX₀
  have hR : 0<‖B₀.c.x‖ := (E.R₀_pos.trans_le (ha.trans (ha'.trans (le_max_left _ _)))).trans hX
  obtain ⟨d,hVal,hRate⟩ := hGap x₀ s
  apply other_end_actual_matched_physical_corner_prefixes_contradict_uniform_coalescence H E x₀ s
    ‖B₀.c.x‖ E.exponent C (d B₀.c.l) hR E.af.1 hC.le hClose
  intro T
  obtain ⟨S',hTS,y,hP⟩ := hLong A b₀ ha' hRoomSm B₀ hX (max T 0)
  have hS : 0<S' := (le_max_right _ _).trans_lt hTS
  obtain ⟨c,l,hx,hl,_,h₀,hLoc⟩ := hP
  have hRad := hGrowth x₀ s A hv' c l S' hS.le h₀ hLoc
  have hit (t : ℝ) (ht : t∈Icc 0 S') :
      ∃ D : OtherEndOriginalCornerSheetRoom Q x₀ s, D.c.x=c t ∧ D.c.l=l t ∧
        0<d (l t) ∧ d (l t)^2=Q.raw.otherEndActualCutBilinear Q.selectedEnd D.c.x (D.c.v-D.c.w) (D.c.v-D.c.w) := by
    obtain ⟨hFar,_,D,hD,hL,hSl⟩ := (hLoc t ht).2.2.self_of_nhds
    have hh := hVal D (hD.symm ▸ he'.trans_lt hFar) hSl
    exact ⟨D,hD,hL,hL ▸ hh⟩
  obtain ⟨D,hx',_,_,heq⟩ := hit S' ⟨hS.le,le_rfl⟩
  refine ⟨S',(le_max_left _ _).trans_lt hTS,D.c,d ∘ l,?_,congrArg d hl,?_,?_,?_⟩
  · rw [hx',←hx]
    exact (hRad S' ⟨hS.le,le_rfl⟩).1
  · rw [Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric] at heq
    exact heq
  · intro t ht
    obtain ⟨_,_,_,hPos,_⟩ := hit t ht
    exact hPos
  · intro t ht
    obtain ⟨D',hD,hBound⟩ := hRate A he' c l t (hLoc t ht)
    have hGt := (hRad t ht).1
    rw [hx] at hGt
    have hPow := other_end_actual_true_radial_square_growth_dominates_every_finite_time_AF_log_price
      ‖B₀.c.x‖ ‖c t‖ t E.exponent hR (norm_nonneg _) E.af.1 hGt
    exact ⟨D',hD,hBound.trans (mul_le_mul_of_nonneg_left hPow hC.le)⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_cofinal_corners_and_physical_uniform_coalescence_are_incompatible_from_indefinite_true_prefixes
