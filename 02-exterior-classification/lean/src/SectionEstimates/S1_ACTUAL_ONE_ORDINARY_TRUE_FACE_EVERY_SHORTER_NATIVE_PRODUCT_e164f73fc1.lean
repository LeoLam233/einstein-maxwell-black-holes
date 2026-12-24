import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_SIGNED_HORIZON_FUNCTION_PAYS_ITS_EXACT_SMOOTH_HEIGHT_IN_THE_ORIGINAL_TEMPORAL_BOX_R5

open Set Filter Function Topology Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- At a genuine ordinary face every sufficiently short native
temporal product has an open visible transverse screen. Its only
geometric endpoint is the exact smooth height of the true face;
the opposite cap is the artificial product height. This is the
same interval used to read the retained old-cut sides. -/
theorem actualS1_one_increasing_original_ordinary_face_pays_a_true_open_visible_screen_for_either_actual_side
    (E : Set (SpaceModel×ℝ)) (F : SpaceModel×ℝ→ℝ)
    (p : SpaceModel) (a : ℝ) (upper : Bool)
    (F₀ : F (p,a)=0) (Fd : ContDiffAt ℝ ∞ F (p,a))
    (FS : ∀ᶠ q in 𝓝 (p,a),ContDiffAt ℝ ∞ F q)
    (FP : 0<fderiv ℝ F (p,a) (0,1))
    (actual : ∀ᶠ q in 𝓝 (p,a),q∈E↔if upper then F q<0 else 0<F q) :
    ∃ (h : SpaceModel→ℝ) (ρ₀ : ℝ),h p=a∧0<ρ₀∧
      ∀ ρ∈Ioc (0:ℝ) ρ₀,∃ r>0,
        let I := Ioo (a-ρ) (a+ρ)
        let lo := fun y=>if upper then a-ρ else h y
        let hi := fun y=>if upper then h y else a+ρ
        ContDiffOn ℝ ∞ h (ball p r)∧
        ∀ y∈ball p r, h y∈I ∧ lo y<hi y ∧ ∀ t∈I,(y,t)∈E↔lo y<t∧t<hi y := by
  obtain ⟨h,h₀,_,R,R₀,V⟩ := actualS1_true_increasing_horizon_constraint_pays_exact_smooth_height_and_sign_on_temporal_product
    F p a F₀ Fd FS FP
  obtain ⟨d,d₀,D⟩ := Metric.mem_nhds_iff.mp actual
  let ρ₀ := min (d/2) R
  have ρP : 0<ρ₀ := lt_min (half_pos d₀) R₀
  refine ⟨h,ρ₀,h₀,ρP,?_⟩
  intro ρ T
  have ρR : ρ≤R := T.2.trans (min_le_right _ _)
  have ρd : ρ≤d/2 := T.2.trans (min_le_left _ _)
  obtain ⟨s,s₀,HS,S⟩ := V ρ ⟨T.1,ρR⟩
  let r := min d s
  have r₀ : 0<r := lt_min d₀ s₀
  have rs : ball p r⊆ball p s := ball_subset_ball (min_le_right _ _)
  refine ⟨r,r₀,HS.mono rs,?_⟩
  intro y Y
  obtain ⟨hI,_,Q⟩ := S y (rs Y)
  refine ⟨hI,?_,?_⟩
  · cases upper
    · exact hI.2
    · exact hI.1
  intro t U
  have q : (y,t)∈ball (p,a) d := by
    change max (dist y p) (dist t a)<d
    refine max_lt_iff.mpr ⟨Y.trans_le (min_le_left _ _),?_⟩
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith only [U.1,ρd,d₀],by linarith only [U.2,ρd,d₀]⟩
  cases upper
  · exact (D q).trans (((Q t U).1).trans ⟨fun x=>⟨x,U.2⟩,And.left⟩)
  · have P : F (y,t)<0↔t<h y := by
      constructor
      · intro C
        rcases lt_trichotomy t (h y) with L|L|L
        · exact L
        · exact False.elim ((ne_of_lt C) ((Q t U).2.mpr L.symm))
        · exact False.elim ((not_lt_of_ge C.le) ((Q t U).1.mpr L))
      · intro L
        have N : ¬0<F (y,t) := fun P=>(not_lt_of_ge L.le) ((Q t U).1.mp P)
        exact lt_of_le_of_ne (le_of_not_gt N) (fun Z=>L.ne ((Q t U).2.mp Z).symm)
    exact (D q).trans (P.trans ⟨fun x=>⟨U.1,x⟩,And.right⟩)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_one_increasing_original_ordinary_face_pays_a_true_open_visible_screen_for_either_actual_side
