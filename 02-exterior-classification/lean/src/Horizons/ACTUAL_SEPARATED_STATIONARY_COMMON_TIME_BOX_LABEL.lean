import TOD6_HORIZON_ACTUAL_SEPARATED_STATIONARY_ARC_SAME_LABEL
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

/-- A single physical chart works simultaneously for all sufficiently
small times and all sufficiently near points on one actual side. -/
theorem original_actual_stationary_local_time_box_preserves_selected_label
    (F : ℝ × X → X) (hF : Continuous F) (hZero : ∀ x, F (0,x) = x)
    (E U V W : Set X) (hU : IsOpen U) (p : X) (hp : p ∈ U)
    (hV : IsOpen V) (hW : IsOpen W) (hDis : Disjoint V W) (hVE : V ⊆ E)
    (hPres : ∀ s, MapsTo (fun x => F (s,x)) E E)
    (hCov : E ∩ U ⊆ V ∪ W) :
    ∃ ε > 0, ∃ U' ∈ 𝓝 p, ∀ x ∈ V ∩ U',
      ∀ s ∈ Icc (-ε) ε, F (s,x) ∈ V := by
  have hm : F ⁻¹' U ∈ 𝓝 ((0:ℝ),p) :=
    hF.continuousAt.tendsto (by rw [hZero]; exact hU.mem_nhds hp)
  rw [nhds_prod_eq] at hm
  obtain ⟨I,hI,U',hU',hIU⟩ := Filter.mem_prod_iff.mp hm
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp hI
  let ε := r/2
  have hε : 0 < ε := half_pos hr
  refine ⟨ε,hε,U',hU',?_⟩
  intro x hx
  let f := fun s : ℝ => F (s,x)
  have hf : Continuous f := hF.comp (continuous_id.prodMk continuous_const)
  have hM : MapsTo f (Icc (-ε) ε) (V∪W) := by
    intro s hs
    have hsB : s ∈ ball (0:ℝ) r := by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
      exact ⟨lt_of_lt_of_le (by dsimp [ε]; linarith) hs.1,lt_of_le_of_lt hs.2 (half_lt_self hr)⟩
    exact hCov ⟨hPres s (hVE hx.1),hIU ⟨hR hsB,hx.2⟩⟩
  have hs0 : (0:ℝ) ∈ Icc (-ε) ε := ⟨neg_nonpos.mpr hε.le,hε.le⟩
  exact original_actual_labeled_side_persists_along_continuous_stationary_arc V W hV hW hDis
    f (-ε) ε hf.continuousOn hM 0 hs0 (by simpa only [f,hZero] using hx.1)

end
end EMClassification
#print axioms EMClassification.original_actual_stationary_local_time_box_preserves_selected_label