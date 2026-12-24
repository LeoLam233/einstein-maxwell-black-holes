import TOD4_TOD5_S1_ACTUAL_ORDINARY_HORIZON_LABEL_IS_THE_FULL_ORIGINAL_EXTERIOR_GERM_R2
import TOD4_TOD5_S1_ACTUAL_SAME_SELECTED_CORNER_HAS_ONE_STRICT_INWARD_NATIVE_VECTOR
import TOD4_TOD5_S1_ACTUAL_ORIGINAL_CHRONOLOGY_STRATA_AND_SELECTED_EPIGRAPH
import TOD6_HORIZON_ACTUAL_SEPARATED_INTERIOR_CANONICAL_GERM_R3
import TOD6_HORIZON_ACTUAL_ORDINARY_OWN_SMOOTH_SIGNED_BOUNDARY_R5_EXACT

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- A true ordinary future sheet is a smooth signed graph with
the negative written vertical pointing strictly into the real
exterior. This uses exact original height derivative. -/
theorem ClassificationInput.actualS1_original_ordinary_future_signed_sheet_gets_a_true_inward_native_vector
    (H : ClassificationInput (M:=M) (S:=S)) {p : M}
    (P : p∈H.HplusClosed) (F : p∈chronoFuture H.g H.timeDirection H.saturatedEnd) :
    let e := extChartAt STModel p
    let z := e p
    ∃ (f : SpaceTimeModel→ℝ) (v : SpaceTimeModel),
      f z=0 ∧ ContDiffAt ℝ ∞ f z ∧ (fderiv ℝ f z) v=1 ∧
      (∀ᶠ q in 𝓝 p,q∈H.outside↔0<f (e q)) := by
  intro e z
  obtain ⟨_,_,_,D,DS⟩ := H.original_future_horizon_smooth_physical_rigidity P F
  obtain ⟨f,_,Z,S,J,G⟩ := D.actual_ordinary_own_smooth_horizon_signed_boundary_with_exact_height DS
  let L := (fluxBoxFrame 1 (by norm_num)).trans D.L
  refine ⟨f,L (-1,0),Z,S,?_,G⟩
  rw [J]
  change -(originalCornerCommonBoxConormal (fderiv ℝ D.b 0) (L.symm (L (-1,0))))=1
  rw [L.symm_apply_apply]
  simp [originalCornerCommonBoxConormal]

/-- Every original label in the separated closed exterior has
its own true native inward constant and independent incident
constraints. Inside there are none, on an ordinary sheet
there is one, and at the true corner there are two. The empty
constraints are written as the constant one for one common
interface; no irrelevant outward sign is asserted there. -/
theorem ClassificationInput.actualS1_every_original_label_admits_smooth_native_inward_constraints_on_the_same_branch
    (H : ClassificationInput (M:=M) (S:=S))
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) :
    let p := l.point
    let e := extChartAt STModel p
    let z := e p
    ∃ (f g : SpaceTimeModel→ℝ) (v : SpaceTimeModel),
      l.germ=𝓝[{q | 0<f (e q) ∧ 0<g (e q)}] p ∧
      ContDiffAt ℝ ∞ f z ∧ ContDiffAt ℝ ∞ g z ∧ 0≤f z ∧ 0≤g z ∧
      (f z=0→0<fderiv ℝ f z v) ∧ (g z=0→0<fderiv ℝ g z v) := by
  intro p e z
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  let F := chronoFuture H.g H.timeDirection H.saturatedEnd
  have cl := original_actual_side_germ_base_point_in_exterior_closure H.outside l
  have X := H.actualS1_original_chronology_exact_strata_on_exterior_closure cl
  have eq {V W : Set M} (T : ∀ᶠ q in 𝓝 p,q∈V↔q∈W) : 𝓝[V] p=𝓝[W] p :=
    nhdsWithin_eq_iff_eventuallyEqSet.mpr (T.mono (fun _ N=>propext N))
  have ordinary (G : l.germ=𝓝[H.outside] p) (f : SpaceTimeModel→ℝ) (v : SpaceTimeModel)
      (Z : f z=0) (S : ContDiffAt ℝ ∞ f z) (R : fderiv ℝ f z v=1)
      (J : ∀ᶠ q in 𝓝 p,q∈H.outside↔0<f (e q)) :
      ∃ (f g : SpaceTimeModel→ℝ) (v : SpaceTimeModel),
      l.germ=𝓝[{q | 0<f (e q) ∧ 0<g (e q)}] p ∧
      ContDiffAt ℝ ∞ f z ∧ ContDiffAt ℝ ∞ g z ∧ 0≤f z ∧ 0≤g z ∧
      (f z=0→0<fderiv ℝ f z v) ∧ (g z=0→0<fderiv ℝ g z v) := by
    refine ⟨f,fun _=>1,v,G.trans (eq ?_),S,contDiffAt_const,Z.symm ▸ le_rfl,zero_le_one,?_,?_⟩
    · exact J.mono (fun _ X=>X.trans ⟨fun Y=>⟨Y,zero_lt_one⟩,And.left⟩)
    · intro _
      rw [R]
      exact zero_lt_one
    · intro W
      exact (one_ne_zero W).elim
  by_cases D : p∈H.outside
  · have L : l.germ=𝓝 p := original_exterior_interior_all_label_filters_are_actual_nhds H.outside l D
    refine ⟨fun _=>1,fun _=>1,0,?_,contDiffAt_const,contDiffAt_const,zero_le_one,zero_le_one,
      (fun Y=>(one_ne_zero Y).elim),(fun Y=>(one_ne_zero Y).elim)⟩
    rw [L,show {q : M|0<(1:ℝ)∧0<(1:ℝ)}=univ by ext; simp,nhdsWithin_univ]
  by_cases B : p∈F
  · have A : p∉P := fun T=>D ⟨T,B⟩
    have O : p∈H.Hplus := X.2.2.1.mpr ⟨A,B⟩
    obtain ⟨f,v,Z,S,R,J⟩ := H.actualS1_original_ordinary_future_signed_sheet_gets_a_true_inward_native_vector O.1 B
    exact ordinary (H.actualS1_each_true_ordinary_label_is_full_exterior_germ (Or.inl ⟨O.1,B⟩) l rfl)
      f v Z S R J
  by_cases A : p∈P
  · have O : p∈H.Hminus := X.2.1.mpr ⟨A,B⟩
    have U : p∈H.horizonTimeReverse.HplusClosed := by
      rw [H.horizonTimeReverse_future_horizon]
      exact O.1
    have W : p∈chronoFuture H.horizonTimeReverse.g H.horizonTimeReverse.timeDirection
      H.horizonTimeReverse.saturatedEnd := by rwa [H.horizonTimeReverse_chronoFuture]
    obtain ⟨f,v,Z,S,R,J⟩ := H.horizonTimeReverse.actualS1_original_ordinary_future_signed_sheet_gets_a_true_inward_native_vector U W
    rw [H.horizonTimeReverse_outside] at J
    exact ordinary (H.actualS1_each_true_ordinary_label_is_full_exterior_germ (Or.inr ⟨O.1,A⟩) l rfl)
      f v Z S R J
  · have both := X.2.2.2.mpr ⟨A,B⟩
    obtain ⟨D,_,side,f,g,_,_,_,G,L,R,S,T,Fd,Gd,J⟩ :=
      H.actual_selected_corner_label_signed_germ_keeps_its_future_column l both.1 both.2
    obtain ⟨_,V,W,_⟩ := D.actualS1_same_native_corner_spatial_axis_with_midclock_is_inward_to_both_faces
    let v := D.frame ((fderiv ℝ D.lowerSpatialContinuation 0 D.axis+
      fderiv ℝ D.upperSpatialContinuation 0 D.axis)/2,D.axis)
    obtain ⟨U,U'⟩ := D.same_box_center_continuations_have_original_first_jet
    refine ⟨f,g,v,G.trans (eq J),S,T,L.symm ▸ le_rfl,R.symm ▸ le_rfl,?_,?_⟩
    · intro _
      rw [Fd,U'.2]
      exact V
    · intro _
      rw [Gd,U.2]
      exact W

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_ordinary_future_signed_sheet_gets_a_true_inward_native_vector
#print axioms EMClassification.ClassificationInput.actualS1_every_original_label_admits_smooth_native_inward_constraints_on_the_same_branch
