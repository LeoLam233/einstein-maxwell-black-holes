import TOD6_OTHER_END_ACTUAL_FIXED_DISK_UNIFORM_LOCAL_COMPARISON_R2
import TOD6_OTHER_END_ACTUAL_SAME_LABEL_SECTION_CLIPS_STRICT_PRESSURE_R2
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))
local notation "X" => OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)

/-- The closed radial carrier is used to take limits, not as the domain
of each ambient inverse room. At a radial boundary a room only needs
comparison and uniqueness on the carrier. Continuation requests a
whole inverse section strictly between the two retained radii. -/
theorem other_end_actual_fixed_disk_from_inverse_rooms_across_radial_cutoff
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (K : Set X) (hK : IsClosed K) (G : X → SpaceModel) (hGC : ContinuousOn G K)
    (hSame : ∀ l ∈ K, l.point = E.ι (G l))
    (π₀ : SpaceModel →L[ℝ] LabelPlane) (f : X → ℝ) (hf : ContinuousOn f K)
    (a C L r : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L) (hr : 0 < r)
    (x : X) (hx : x ∈ K) (hFar : E.R₀ < ‖G x‖-L*r)
    (hInit : a+C*r < f x) (W : Set LabelPlane) (lo hi : ℝ)
    (hLo : lo < ‖G x‖-L*r) (hHi : ‖G x‖+L*r < hi)
    (hCover : ∀ l ∈ K, a < f l → π₀ (G l) ∈ W)
    (hRooms : ∀ q ∈ K, a < f q →
      ∃ U ∈ 𝓝 q, ∃ V : Set LabelPlane, IsOpen V ∧ π₀ (G q) ∈ V ∧
      ∃ A : LabelPlane → X, ContinuousOn A V ∧
      (∀ y ∈ V, π₀ (G (A y)) = y) ∧
      (∀ l ∈ U ∩ K, π₀ (G l) ∈ V → A (π₀ (G l)) = l) ∧
      (∀ y z, y ∈ V → z ∈ V →
        dist (G (A y)) (G (A z)) ≤ L * dist y z ∧
        dist (f (A y)) (f (A z)) ≤ C * dist y z) ∧
      (lo < ‖G q‖ → ‖G q‖ < hi →
        ∃ V₀ : Set LabelPlane, IsOpen V₀ ∧ π₀ (G q) ∈ V₀ ∧ V₀ ⊆ V ∧ MapsTo A V₀ K)) :
    ball (π₀ (G x)) r ⊆ W := by
  have hπ : ContinuousOn (π₀ ∘ G) K := π₀.continuous.comp_continuousOn hGC
  apply H.other_end_actual_fixed_disk_from_same_uniform_local_comparison
    E K hK G hGC hSame π₀ f hf a C L r hC hL hr x hx hFar hInit W lo hi hLo hHi hCover
  · intro q
    obtain ⟨U,hU,V,hV,hqV,A,_,_,hBack,_,_⟩ := hRooms q q.property.1 q.property.2
    obtain ⟨B,hB,hBV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (hπ q q.property.1 (hV.mem_nhds hqV))
    refine ⟨Subtype.val ⁻¹' (U ∩ B),continuous_subtype_val.continuousAt
      (Filter.inter_mem hU hB),?_⟩
    intro u hu v hv hv'
    apply Subtype.ext
    have huA := hBack u ⟨hu.1,u.property.1⟩ (hBV ⟨hu.2,u.property.1⟩)
    have hvA := hBack v ⟨hv.1,v.property.1⟩ (hBV ⟨hv.2,v.property.1⟩)
    exact huA.symm.trans ((congrArg A hv').trans hvA)
  · intro y _ P q hq hqP hql hqh b hb hB
    obtain ⟨U,hU,V,_,hqV,A,hA,hRead,hBack,_,hInterior⟩ := hRooms q hq hqP
    obtain ⟨V₀,hV₀,hqV₀,hIn,hRange⟩ := hInterior hql hqh
    have hBase := hBack q ⟨mem_of_mem_nhds hU,hq⟩ hqV
    exact other_end_actual_closed_label_section_clips_by_same_strict_pressure
      K (π₀ ∘ G) f a A V₀ hV₀ (hA.mono hIn) hRange hf (fun y hy => hRead y (hIn hy))
      q hqV₀ hBase hqP P (continuous_const.add (continuous_id.smul continuous_const))
      b 1 hb.2 hB.symm
  · intro q hq
    obtain ⟨U,hU,V,hV,hqV,A,_,_,hBack,hSizes,_⟩ := hRooms q hq.1 hq.2
    obtain ⟨B,hB,hBV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hπ q hq.1 (hV.mem_nhds hqV))
    refine ⟨U ∩ B,Filter.inter_mem hU hB,?_⟩
    intro u v hu hv
    have huV := hBV ⟨hu.1.2,hu.2.1⟩
    have hvV := hBV ⟨hv.1.2,hv.2.1⟩
    have huA := hBack u ⟨hu.1.1,hu.2.1⟩ huV
    have hvA := hBack v ⟨hv.1.1,hv.2.1⟩ hvV
    simpa only [Function.comp_apply,huA,hvA] using hSizes _ _ huV hvV

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_fixed_disk_from_inverse_rooms_across_radial_cutoff
