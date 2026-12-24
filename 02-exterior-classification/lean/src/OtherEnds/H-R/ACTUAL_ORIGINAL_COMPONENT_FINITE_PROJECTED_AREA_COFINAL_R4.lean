import TOD6_OTHER_END_ACTUAL_ORIGINAL_COMPONENT_CARTESIAN_WINDOWS_R5
import TOD6_OTHER_END_ACTUAL_FORWARD_LEVEL_UNIFORM_PROJECTED_AREA_R8
import TOD6_OTHER_END_ACTUAL_BACKWARD_LEVEL_UNIFORM_PROJECTED_AREA_R8
import TOD6_OTHER_END_ACTUAL_CARTESIAN_PROJECTION_MONOTONE_WINDOWS_R4
import TOD6_OTHER_END_ACTUAL_COMPACT_FRONTIER_THREE_LEVELS
import TOD6_OTHER_END_ACTUAL_CUT_OUTSIDE_COFINAL_SELECTED_TUBE
open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ENNReal
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput

/-- A genuine nonselected original end has finite projected area on
the original distinguished cut component. This does not assert its
boundedness; the later disk-lift argument pays for that. -/
theorem other_end_actual_original_component_has_finite_cartesian_projection
    (H : ClassificationInput (M:=M) (S:=S))
    (x₀ : H.outside) (hx₀ : x₀ ∈ H.cutInExterior)
    (x : SpaceModel) (hx : H.R < ‖x‖)
    (A : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (r₀ t₀ : ℝ) (hDis : Disjoint (endTail A.ι r₀) (endTail H.selectedEnd.ι t₀))
    (P : SpaceModel →L[ℝ] LabelPlane) (hP : ∀ v, ‖P v‖ ≤ ‖v‖)
    (e : SpaceModel) (he : P e = 0) (L : SpaceModel →L[ℝ] ℝ) (heL : 0 < L e)
    {R : ℝ} (hR : H.R < R) (hRt : t₀ < R) (hs : H.GoodSphere R) (hs' : H.horizonTimeReverse.GoodSphere R)
    (a₀ : ActualEndUnitSphere)
    (hB : IsCompact (range (H.actualSphereChart hR)))
    (hTail : ∀ q ∈ range (H.actualSphereChart hR), q.val ∈ endTail H.selectedEnd.ι H.R) :
    ∃ r > A.R₀, volume (P '' {u : SpaceModel | r < ‖u‖ ∧
      ∃ p ∈ H.cutComponent x₀, p.val = A.ι u}) < (⊤ : ENNReal) := by
  let B := range (H.actualSphereChart hR)
  have hN : B.Nonempty := ⟨H.actualSphereChart hR a₀,mem_range_self a₀⟩
  obtain ⟨r₁,hr₁,a,b,hO,ha,hb,hRead,hComp⟩ :=
    H.other_end_actual_original_component_cartesian_window_package x₀ hx₀ x hx B hB hN hTail A
  obtain ⟨C,r₂,hC,hr₂,hF⟩ := other_end_actual_forward_arrival_level_uniform_projected_area
    (H:=H) A P hP x₀ x hx hR hs a₀
  obtain ⟨C',r₃,hC',hr₃,hB'⟩ := other_end_actual_backward_arrival_level_uniform_projected_area
    (H:=H) A P hP x₀ x hx hR hs' a₀
  let r := max (max r₁ (max r₂ r₃)) r₀ + 1
  have h0 : r₀ < r := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have hBase : max r₁ (max r₂ r₃) < r := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have h1 : r₁ < r := (le_max_left _ _).trans_lt hBase
  have h2 : r₂ < r := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hBase
  have h3 : r₃ < r := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hBase
  have hr : A.R₀ < r := hr₁.trans h1
  refine ⟨r,hr,?_⟩
  let O := {u : SpaceModel | A.R₀ < ‖u‖ ∧ ∃ p ∈ H.cutComponent x₀, p.val = A.ι u}
  let Ω := {u : SpaceModel | r < ‖u‖ ∧ ∃ p ∈ H.cutComponent x₀, p.val = A.ι u}
  let K := fun n : ℕ => {u : SpaceModel | u ∈ O ∧ r ≤ ‖u‖ ∧ a u ≤ n ∧ b u ≤ n}
  let Q : Set LabelPlane := closedBall 0 r
  let F (n : ℕ) := P '' {u : SpaceModel | r ≤ ‖u‖ ∧ ∃ p : H.outside, A.ι u = p.val ∧
    p.val ∈ H.rayRegion R ∧ H.otherEndActualForwardArrival B p = n}
  let G (n : ℕ) := P '' {u : SpaceModel | r ≤ ‖u‖ ∧ ∃ p : H.outside, A.ι u = p.val ∧
    p.val ∈ H.rayRegion R ∧ H.otherEndActualBackwardArrival B p = n}
  have hK : ∀ n, IsCompact (K n) := fun n => hComp r h1.le n
  have hMono : Monotone K := by
    intro m n hm u hu
    exact ⟨hu.1,hu.2.1,hu.2.2.1.trans (by exact_mod_cast hm),hu.2.2.2.trans (by exact_mod_cast hm)⟩
  have hEx : Ω ⊆ ⋃ n, K n := by
    intro u hu
    obtain ⟨n,hn⟩ := exists_nat_gt (max (a u) (b u))
    exact mem_iUnion.mpr ⟨n,⟨hr.trans hu.1,hu.2⟩,hu.1.le,
      (le_max_left _ _).trans hn.le,(le_max_right _ _).trans hn.le⟩
  have hBd (n : ℕ) : P '' frontier (K n) ⊆ Q ∪ F n ∪ G n := by
    rintro _ ⟨u,hu,rfl⟩
    have huK : u ∈ K n := (hK n).isClosed.closure_eq ▸ hu.1
    obtain ⟨huO,huR,hua,hub⟩ := huK
    rcases other_end_actual_compact_arrival_frontier_three_original_levels O (K n) hO
        (hK n).isClosed (fun z : SpaceModel => ‖z‖) a b r n
        continuous_norm.continuousOn ha hb (fun _ => Iff.rfl) hu with hRad | hFor | hBack
    · exact Or.inl (Or.inl (mem_closedBall.mpr (by rw [dist_zero_right,←hRad]; exact hP u)))
    · have huO' := huO
      obtain ⟨_,p,hp,hE⟩ := huO'
      have hReg := H.other_end_actual_cut_point_outside_cofinal_selected_tail_is_in_ray_region p
        (connectedComponentIn_subset _ _ hp) R t₀ hRt
        (fun hSel => Set.disjoint_left.mp hDis ⟨u,h0.trans_le huR,hE.symm⟩ hSel)
      exact Or.inl (Or.inr ⟨u,⟨huR,p,hE.symm,hReg,(hRead u huO p hE).1.symm.trans hFor⟩,rfl⟩)
    · have huO' := huO
      obtain ⟨_,p,hp,hE⟩ := huO'
      have hReg := H.other_end_actual_cut_point_outside_cofinal_selected_tail_is_in_ray_region p
        (connectedComponentIn_subset _ _ hp) R t₀ hRt
        (fun hSel => Set.disjoint_left.mp hDis ⟨u,h0.trans_le huR,hE.symm⟩ hSel)
      exact Or.inr ⟨u,⟨huR,p,hE.symm,hReg,(hRead u huO p hE).2.symm.trans hBack⟩,rfl⟩
  have hBound := other_end_actual_cartesian_end_has_finite_projected_area_from_windows
    volume P e he L heL Ω K hK hMono hEx Q F G (volume Q) C C'
    le_rfl (fun n => hF r h2 n) (fun n => hB' r h3 n) hBd
  exact hBound.trans_lt (ENNReal.add_lt_top.2
    ⟨ENNReal.add_lt_top.2 ⟨(isCompact_closedBall (0:LabelPlane) r).measure_lt_top,hC⟩,hC'⟩)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_component_has_finite_cartesian_projection









