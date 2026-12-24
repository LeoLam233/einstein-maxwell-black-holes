import TOD6_OTHER_END_ACTUAL_INTRINSIC_MARKED_UNIT_ARC_STAYS_IN_BOTH_FIXED_ORIGINAL_SHEETS
import TOD6_OTHER_END_ACTUAL_SQUARED_RADIUS_ACCEL_NO_EXIT_R4
import TOD6_OTHER_END_ACTUAL_CORNER_FINITE_PHASE_LIMIT_R2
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


/-- A finite candidate is a genuine finite marked unit arc, all the way
through each endpoint as a germ. Its initial derivative fixes the outward
branch; orientation is not required away from that one initial choice. -/
def OtherEndMarkedCornerPrefix (Q : OriginalKIDEndContext (M:=M) (S:=S)) (x₀ : Q.raw.outside)
    (s A : ℝ) (x : SpaceModel) (l₀ : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside))
    (b : ℝ) (l₁ : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)) : Prop :=
  ∃ (c : ℝ→SpaceModel) (l : ℝ→OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)),
    c 0=x ∧ l 0=l₀ ∧ l b=l₁ ∧ 0≤deriv (fun t => ‖c t‖^2) 0 ∧
    ∀ t∈Icc 0 b, OtherEndOriginalSmallMarkedArcAt Q x₀ s A c l t

/-- All endpoint positions of a prefix up to bounded time stay in a closed
Cartesian annulus. Both the finite-speed upper bound and the outward
lower bound concern the same curve that will subsequently be prolonged. -/
theorem other_end_actual_genuine_smooth_curve_with_radial_acceleration_and_speed_bound_stays_in_one_annulus
    (c : ℝ→SpaceModel) (b : ℝ) (hb : 0≤b)
    (hC : ∀ t∈Icc 0 b, ContDiffAt ℝ 2 c t)
    (hV : ∀ t∈Icc 0 b, ‖deriv c t‖≤2)
    (hR : ∀ t∈Ioo 0 b, 1≤deriv (deriv (fun z => ‖c z‖^2)) t)
    (h₀ : 0≤deriv (fun z => ‖c z‖^2) 0) :
    ∀ t∈Icc 0 b, ‖c 0‖^2+t^2/2≤‖c t‖^2 ∧ ‖c t‖≤‖c 0‖+2*t := by
  let q := fun t => ‖c t‖^2
  have hQ (t : ℝ) (ht : t∈Icc 0 b) : ContDiffAt ℝ 2 q t := by
    have hCoord (i : Ix3) : ContDiffAt ℝ 2 (fun a => c a i) t :=
      (show SpaceModel →L[ℝ] ℝ from EuclideanSpace.proj i).contDiff.contDiffAt.comp t (hC t ht)
    have hSq : ContDiffAt ℝ 2 (fun a => ∑ i : Ix3, (c a i)^2) t := ContDiffAt.sum (fun i _ => (hCoord i).pow 2)
    exact hSq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => EuclideanSpace.real_norm_sq_eq (c z))
  have hIn (t : ℝ) (ht : t∈Ioo 0 b) : t∈Icc 0 b := ⟨ht.1.le,ht.2.le⟩
  have hRad := other_end_actual_squared_radius_stays_in_open_tail q b hb
    (fun t ht => (hQ t ht).continuousAt.continuousWithinAt)
    (fun t ht => ((hQ t ht).derivWithin (m:=1) (by decide)).continuousAt.continuousWithinAt)
    (fun t ht => (hQ t (hIn t ht)).differentiableAt (by decide))
    (fun t ht => ((hQ t (hIn t ht)).derivWithin (m:=1) (by decide)).differentiableAt_one)
    h₀ hR
  intro t ht
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le (f:=c)
    (fun z hz => (hC z hz).differentiableAt (by decide)) hV (convex_Icc 0 b) (left_mem_Icc.mpr hb) ht
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] at hm
  have hTr := norm_add_le (c t-c 0) (c 0)
  rw [sub_add_cancel] at hTr
  exact ⟨hRad t ht,by linarith only [hm,hTr]⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_genuine_smooth_curve_with_radial_acceleration_and_speed_bound_stays_in_one_annulus
