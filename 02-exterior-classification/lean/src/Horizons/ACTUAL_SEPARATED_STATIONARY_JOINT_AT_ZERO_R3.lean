import TOD6_HORIZON_ACTUAL_SEPARATED_LOCAL_PROJECTION_JOINT_LIFT_R3
import TOD6_HORIZON_ACTUAL_SEPARATED_STATIONARY_LIFT_GERM_SAME_WINDOW
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

theorem original_actual_labeled_stationary_action_continuous_at_zero
    (E : Set X) (F : ℝ → X ≃ₜ X) (hE : ∀ s, F s '' E = E)
    (hF : Continuous (fun z : ℝ × X => F z.1 z.2))
    (h0 : ∀ x, F 0 x = x)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels E))
    (U V W : Set X) (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    (hDis : Disjoint V W) (hVE : V ⊆ E) (hCov : E ∩ U ⊆ V∪W)
    (hlU : l.point ∈ U) (hlV : V ∈ l.germ)
    (hBranch : ∀ p ∈ U, ∃ B : OriginalLocalExteriorBranchPair E p, B.pos = V ∧ B.neg = W) :
    ContinuousAt (fun z : ℝ × OriginalExteriorSideGerm (originalExteriorSideLabels E) =>
      originalActualExteriorLiftHomeomorph E (F z.1) (hE z.1) z.2) (0,l) := by
  let G := fun z : ℝ × OriginalExteriorSideGerm (originalExteriorSideLabels E) =>
    originalActualExteriorLiftHomeomorph E (F z.1) (hE z.1) z.2
  let π : OriginalExteriorSideGerm (originalExteriorSideLabels E) → X :=
    OriginalExteriorSideGerm.point
  let S := OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels E) U V
  have hπ : Continuous π := OriginalExteriorSideGerm.point_continuous
  have hlS : l ∈ S := ⟨hlU,hlV⟩
  have hKeep (t : ℝ) : MapsTo (F t) E E := fun x hx => hE t ▸ ⟨x,hx,rfl⟩
  obtain ⟨ε,hε,A,hA,hMap⟩ := original_actual_stationary_local_time_box_preserves_selected_label
    (fun z : ℝ × X => F z.1 z.2) hF h0 E U V W hU l.point hlU hV hW hDis hVE hKeep hCov
  obtain ⟨B,hBA,hBo,hlB⟩ := mem_nhds_iff.mp hA
  have h0G : G (0,l) = l := by
    apply original_exterior_side_germs_eq_on_point_and_filter
    · exact h0 _
    · change Filter.map (F 0) l.germ = l.germ
      have hId : (F 0 : X → X) = id := funext h0
      rw [hId,Filter.map_id]
  have hCont : Continuous (fun z : ℝ × OriginalExteriorSideGerm (originalExteriorSideLabels E) =>
      F z.1 (π z.2)) :=
    hF.comp (continuous_fst.prodMk (hπ.comp continuous_snd))
  have hStay : ∀ᶠ z in 𝓝 ((0:ℝ),l), G z ∈ S := by
    have hT : ∀ᶠ z : ℝ × OriginalExteriorSideGerm (originalExteriorSideLabels E)
        in 𝓝 ((0:ℝ),l), z.1 ∈ Ioo (-ε) ε :=
      continuous_fst.continuousAt.tendsto (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε,hε⟩)
    have hB' : ∀ᶠ z : ℝ × OriginalExteriorSideGerm (originalExteriorSideLabels E)
        in 𝓝 ((0:ℝ),l), π z.2 ∈ B :=
      (hπ.comp continuous_snd).continuousAt.tendsto (hBo.mem_nhds hlB)
    have hV' : ∀ᶠ z : ℝ × OriginalExteriorSideGerm (originalExteriorSideLabels E)
        in 𝓝 ((0:ℝ),l), V ∈ z.2.germ :=
      continuous_snd.continuousAt.tendsto ((OriginalExteriorSideGerm.isOpen_germ V hV).mem_nhds (show l ∈ OriginalExteriorSideGerm.germOpen V from hlV))
    have hU' : ∀ᶠ z : ℝ × OriginalExteriorSideGerm (originalExteriorSideLabels E)
        in 𝓝 ((0:ℝ),l), F z.1 (π z.2) ∈ U :=
      hCont.continuousAt.tendsto (by rw [h0]; exact hU.mem_nhds hlU)
    filter_upwards [hT,hB',hV',hU'] with z hz hB hVs hUs
    have hTake : MapsTo (F z.1) (V∩B) V :=
      fun x hx => hMap x ⟨hx.1,hBA hx.2⟩ _ (Ioo_subset_Icc_self hz)
    exact ⟨hUs,original_actual_lift_preserves_label_in_common_small_window E B V hBo
      (F z.1) (hE z.1) hTake z.2 hB hVs⟩
  have hP : Tendsto (π ∘ G) (𝓝 ((0:ℝ),l)) (𝓝 (π l)) := by
    have hh := hCont.continuousAt (x:=((0:ℝ),l))
    change Tendsto (π ∘ G) (𝓝 ((0:ℝ),l)) (𝓝 (F 0 (π l))) at hh
    rwa [h0] at hh
  change Tendsto G (𝓝 ((0:ℝ),l)) (𝓝 (G (0,l)))
  rw [h0G]
  exact original_actual_tendsto_from_local_projection_on_one_fixed_label π S
    (original_actual_persistent_label_projection_is_embedding E U V W hBranch) G _ l hlS hStay hP

end
end EMClassification
#print axioms EMClassification.original_actual_labeled_stationary_action_continuous_at_zero