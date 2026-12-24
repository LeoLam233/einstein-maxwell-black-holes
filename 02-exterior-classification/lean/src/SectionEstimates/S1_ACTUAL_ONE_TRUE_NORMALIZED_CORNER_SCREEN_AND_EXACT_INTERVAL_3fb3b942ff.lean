import TOD4_TOD5_S1_ACTUAL_THE_TRUE_TWO_NULL_FACE_GAP_IN_THE_NEW_VERTICAL_BASE_HAS_NONZERO_NATIVE_DIFFERENTIAL_R4
import TOD4_TOD5_S1_ACTUAL_CLOSED_VISIBLE_BASE_IS_EXACTLY_THE_CLOSURE_OF_ITS_POSITIVE_GAP_IN_THE_SAME_REAL_TRANSVERSE_WINDOW_R2

open Set Filter Function Topology Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

set_option maxHeartbeats 2400000 in
/-- In a native time product, the genuinely independent original
faces determine the local selected closed visible screen. Every
collapsed vertical stays in the relative closure of the same
positive-gap side; it is not added as a separate component.
The nonzero gap derivative persists over the entire shortened screen. -/
theorem actualS1_own_true_corner_two_face_interval_and_regular_relative_closed_visible_screen
    (E : Set (SpaceModel×ℝ)) (F G : SpaceModel×ℝ→ℝ)
    (p : SpaceModel) (a : ℝ) (F0 : F (p,a)=0) (G0 : G (p,a)=0)
    (Fd : ContDiffAt ℝ ∞ F (p,a)) (Gd : ContDiffAt ℝ ∞ G (p,a))
    (FS : ∀ᶠ q in 𝓝 (p,a),ContDiffAt ℝ ∞ F q) (GS : ∀ᶠ q in 𝓝 (p,a),ContDiffAt ℝ ∞ G q)
    (FP : 0<fderiv ℝ F (p,a) (0,1)) (GP : 0<fderiv ℝ G (p,a) (0,1))
    (indep : ¬∃ c : ℝ,fderiv ℝ G (p,a)=c•fderiv ℝ F (p,a))
    (actual : ∀ᶠ q in 𝓝 (p,a),q∈E↔0<F q∧G q<0) :
    ∃ (lo hi : SpaceModel→ℝ) (r ρ : ℝ),
      let I := Ioo (a-ρ) (a+ρ)
      lo p=a∧hi p=a∧0<r∧0<ρ∧
      ContDiffOn ℝ ∞ lo (ball p r)∧ContDiffOn ℝ ∞ hi (ball p r)∧
      (∀ y∈ball p r,fderiv ℝ (hi-lo) y≠0) ∧
      ∀ y∈ball p r,lo y∈I∧hi y∈I∧
        (∀ t∈I,(y,t)∈E↔lo y<t∧t<hi y)∧
        (y∈closure {x : SpaceModel | x∈ball p r∧∃ t∈I,(x,t)∈E} ↔ lo y≤hi y) := by
  obtain ⟨lo,hi,L,U,jets,r,ρ,r₀,ρ₀,LS,HS,read⟩ :=
    actualS1_same_two_signed_original_faces_produce_the_exact_visible_vertical_interval E F G p a
      F0 G0 Fd Gd FS GS FP GP actual
  have P : p∈ball p r := mem_ball_self r₀
  have D (h : SpaceModel→ℝ) (S : ContDiffOn ℝ ∞ h (ball p r)) : DifferentiableAt ℝ h p :=
    (S.contDiffAt (isOpen_ball.mem_nhds P)).differentiableAt (by simp)
  have zerofree : fderiv ℝ (hi-lo) p≠0 :=
    actualS1_true_visible_boundary_gap_has_no_critical_point_at_its_original_corner
      (fderiv ℝ F (p,a)) (fderiv ℝ G (p,a)) lo hi p (D lo LS) (D hi HS)
      FP.ne' GP.ne' indep (fun v=>(jets v).1) (fun v=>(jets v).2)
  have hS : ContDiffOn ℝ ∞ (hi-lo) (ball p r) := HS.sub LS
  have Dc : ContinuousAt (fderiv ℝ (hi-lo)) p :=
    ((hS.fderiv_of_isOpen isOpen_ball (m:=0) (by simp)).continuousOn p P).continuousAt
      (isOpen_ball.mem_nhds P)
  have non : ∀ᶠ y in 𝓝 p,fderiv ℝ (hi-lo) y≠0 := Dc.tendsto.eventually
    (isClosed_singleton.isOpen_compl.eventually_mem zerofree)
  obtain ⟨s,s₀,ns⟩ := Metric.mem_nhds_iff.mp non
  let t := min r s
  have t₀ : 0<t := lt_min r₀ s₀
  have sub : ball p t⊆ball p r := ball_subset_ball (min_le_left _ _)
  have hN (y : SpaceModel) (Y : y∈ball p t) : fderiv ℝ (hi-lo) y≠0 :=
    ns (ball_subset_ball (min_le_right _ _) Y)
  let I := Ioo (a-ρ) (a+ρ)
  have E' : {x : SpaceModel | x∈ball p t∧∃ s∈I,(x,s)∈E} =
      ball p t∩{x : SpaceModel | 0<(hi-lo) x} := by
    ext x
    constructor
    · rintro ⟨xT,X⟩
      exact ⟨xT,sub_pos.mpr ((read x (sub xT)).2.2.2.mp X)⟩
    · rintro ⟨xT,X⟩
      exact ⟨xT,(read x (sub xT)).2.2.2.mpr (sub_pos.mp (show 0<hi x-lo x from X))⟩
  refine ⟨lo,hi,t,ρ,L,U,t₀,ρ₀,LS.mono sub,HS.mono sub,hN,?_⟩
  intro y Y
  obtain ⟨lI,hI,R,_⟩ := read y (sub Y)
  refine ⟨lI,hI,R,?_⟩
  have openT : IsOpen (ball p t) := isOpen_ball
  have smooth := hS.mono sub
  have C := actualS1_genuine_open_positive_gap_has_exact_closed_visible_base_in_the_same_window
    (ball p t) openT (hi-lo) smooth.continuousOn
    (fun x X _=>⟨(smooth.contDiffAt (openT.mem_nhds X)).differentiableAt (by simp),hN x X⟩) y Y
  rw [E']
  exact C.trans (show 0≤hi y-lo y↔lo y≤hi y from sub_nonneg)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_own_true_corner_two_face_interval_and_regular_relative_closed_visible_screen
