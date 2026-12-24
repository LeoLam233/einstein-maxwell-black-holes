import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_SIGNED_HORIZON_FUNCTION_PAYS_ITS_EXACT_SMOOTH_HEIGHT_IN_THE_ORIGINAL_TEMPORAL_BOX_R5

open Set Filter Function Topology Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

set_option maxHeartbeats 1800000 in
/-- The chosen real two-face exterior wedge is exactly one
open interval on each original temporal vertical. The two
smooth heights, their true first jets, and their order are
computed in the same original box. A collapsed fibre is a
genuine equality of the two heights, not a merger of labels. -/
theorem actualS1_same_two_signed_original_faces_produce_the_exact_visible_vertical_interval
    (E : Set (SpaceModel×ℝ)) (F G : SpaceModel×ℝ→ℝ)
    (p : SpaceModel) (a : ℝ) (F0 : F (p,a)=0) (G0 : G (p,a)=0)
    (Fd : ContDiffAt ℝ ∞ F (p,a)) (Gd : ContDiffAt ℝ ∞ G (p,a))
    (FS : ∀ᶠ q in 𝓝 (p,a),ContDiffAt ℝ ∞ F q) (GS : ∀ᶠ q in 𝓝 (p,a),ContDiffAt ℝ ∞ G q)
    (FP : 0<fderiv ℝ F (p,a) (0,1)) (GP : 0<fderiv ℝ G (p,a) (0,1))
    (actual : ∀ᶠ q in 𝓝 (p,a),q∈E↔0<F q∧G q<0) :
    ∃ lo hi : SpaceModel→ℝ,lo p=a∧hi p=a ∧
      (∀ v : SpaceModel, fderiv ℝ lo p v= -fderiv ℝ F (p,a) (v,0)/fderiv ℝ F (p,a) (0,1) ∧
        fderiv ℝ hi p v= -fderiv ℝ G (p,a) (v,0)/fderiv ℝ G (p,a) (0,1)) ∧
      ∃ (r ρ : ℝ),0<r∧0<ρ∧ContDiffOn ℝ ∞ lo (ball p r)∧ContDiffOn ℝ ∞ hi (ball p r) ∧
        ∀ y∈ball p r,lo y∈Ioo (a-ρ) (a+ρ)∧hi y∈Ioo (a-ρ) (a+ρ) ∧
        (∀ t∈Ioo (a-ρ) (a+ρ),(y,t)∈E↔lo y<t∧t<hi y) ∧
        ((∃ t∈Ioo (a-ρ) (a+ρ),(y,t)∈E)↔lo y<hi y) := by
  obtain ⟨lo,L0,Ld,R,R0,A⟩ := actualS1_true_increasing_horizon_constraint_pays_exact_smooth_height_and_sign_on_temporal_product
    F p a F0 Fd FS FP
  obtain ⟨hi,U0,Ud,S,S0,B⟩ := actualS1_true_increasing_horizon_constraint_pays_exact_smooth_height_and_sign_on_temporal_product
    G p a G0 Gd GS GP
  obtain ⟨d,d0,P⟩ := Metric.mem_nhds_iff.mp actual
  let ρ := min (d/2) (min R S)
  have ρ0 : 0<ρ := lt_min (half_pos d0) (lt_min R0 S0)
  have ρR : ρ≤R := (min_le_right _ _).trans (min_le_left _ _)
  have ρS : ρ≤S := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r₀,r₀0,Ls,L⟩ := A ρ ⟨ρ0,ρR⟩
  obtain ⟨r₁,r₁0,Us,U⟩ := B ρ ⟨ρ0,ρS⟩
  let r := min d (min r₀ r₁)
  have r0 : 0<r := lt_min d0 (lt_min r₀0 r₁0)
  have rF : ball p r⊆ball p r₀ := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have rG : ball p r⊆ball p r₁ := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  let I := Ioo (a-ρ) (a+ρ)
  refine ⟨lo,hi,L0,U0,fun v=>⟨Ld v,Ud v⟩,r,ρ,r0,ρ0,Ls.mono rF,Us.mono rG,?_⟩
  intro y Y
  obtain ⟨lI,_,l⟩ := L y (rF Y)
  obtain ⟨hI,_,u⟩ := U y (rG Y)
  have read (t : ℝ) (T : t∈I) : (y,t)∈E↔lo y<t∧t<hi y := by
    have q : (y,t)∈ball (p,a) d := by
      change max (dist y p) (dist t a)<d
      apply max_lt_iff.mpr
      refine ⟨Y.trans_le (min_le_left _ _),?_⟩
      rw [Real.dist_eq,abs_lt]
      have E : ρ≤d/2 := min_le_left _ _
      exact ⟨by linarith only [T.1,E,d0],by linarith only [T.2,E,d0]⟩
    have neg : G (y,t)<0↔t<hi y := by
      constructor
      · intro C'
        rcases lt_trichotomy t (hi y) with H|H|H
        · exact H
        · exact False.elim ((ne_of_lt C') ((u t T).2.mpr H.symm))
        · exact False.elim ((not_lt_of_ge C'.le) ((u t T).1.mpr H))
      · intro C'
        have g0 : ¬0<G (y,t) := fun Z=> (not_lt_of_ge C'.le) ((u t T).1.mp Z)
        have gn : G (y,t)≠0 := fun Z=> C'.ne ((u t T).2.mp Z).symm
        exact lt_of_le_of_ne (le_of_not_gt g0) gn
    exact (P q).trans (and_congr (l t T).1 neg)
  refine ⟨lI,hI,read,⟨?_,?_⟩⟩
  · rintro ⟨t,T,E'⟩
    exact ((read t T).mp E').1.trans ((read t T).mp E').2
  · intro H
    obtain ⟨t,L,U⟩ := exists_between H
    have T : t∈I := ⟨lI.1.trans L,U.trans hI.2⟩
    exact ⟨t,T,(read t T).mpr ⟨L,U⟩⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_two_signed_original_faces_produce_the_exact_visible_vertical_interval
