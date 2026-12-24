import TOD4_TOD5_S1_ACTUAL_TWO_ORIGINAL_SIGNED_NULL_FACES_GIVE_THE_EXACT_VISIBLE_INTERVAL_IN_THE_SAME_FIRST_TEMPORAL_BOX_R4

open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- A change of genuine original native coordinates cannot
make the covectors of two independent original null faces
proportional. Its derivative is used on all physical vectors,
not only on the transverse screen. -/
theorem actualS1_original_two_independent_covectors_stay_nonproportional_in_a_true_coordinate_change
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : E→L[ℝ]ℝ) (J : X→L[ℝ]E) (sur : Surjective J)
    (N : ¬∃ a : ℝ,G=a•F) :
    ¬∃ a : ℝ,G.comp J=a•(F.comp J) := by
  rintro ⟨a,Q⟩
  apply N
  refine ⟨a,?_⟩
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨u,rfl⟩ := sur w
  exact congrArg (fun P : X→L[ℝ]ℝ=>P u) Q

/-- If the two original null conormals are independent, their
new actual height gradients cannot coincide. Normalizing each
by its positive true temporal derivative splits off the same
time column, so equality in the remaining columns would
make the full covectors proportional. -/
theorem actualS1_true_opposite_faces_produce_nonzero_signed_visible_gap_differential
    (F G : (SpaceModel×ℝ)→L[ℝ]ℝ)
    (a b : SpaceModel→L[ℝ]ℝ)
    (F0 : F (0,1)≠0) (G0 : G (0,1)≠0)
    (N : ¬∃ c : ℝ,G=c•F)
    (lo : ∀ v : SpaceModel,a v= -F (v,0)/F (0,1))
    (hi : ∀ v : SpaceModel,b v= -G (v,0)/G (0,1)) :
    b-a≠0 := by
  intro E
  have A : b=a := sub_eq_zero.mp E
  apply N
  let c := G (0,1)/F (0,1)
  refine ⟨c,?_⟩
  have cT : c*F (0,1)=G (0,1) := div_mul_cancel₀ _ F0
  have cS (y : SpaceModel) : c*F (y,0)=G (y,0) := by
    have P : -F (y,0)/F (0,1)= -G (y,0)/G (0,1) := (lo y).symm.trans (A ▸ hi y)
    have P' := (div_eq_div_iff F0 G0).mp P
    unfold c
    field_simp [F0]
    linarith only [P']
  apply ContinuousLinearMap.ext
  intro v
  have E : v=(v.1,0)+v.2•((0,1):SpaceModel×ℝ) := by simp
  change G v=c*F v
  calc
    _ = G ((v.1,0)+v.2•((0,1):SpaceModel×ℝ)) := congrArg G E
    _ = c*F ((v.1,0)+v.2•((0,1):SpaceModel×ℝ)) := by
      rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,←cS,←cT]
      ring
    _ = _ := congrArg (fun w=>c*F w) E.symm

theorem actualS1_true_visible_boundary_gap_has_no_critical_point_at_its_original_corner
    (F G : (SpaceModel×ℝ)→L[ℝ]ℝ) (lo hi : SpaceModel→ℝ) (p : SpaceModel)
    (LD : DifferentiableAt ℝ lo p) (HD : DifferentiableAt ℝ hi p)
    (F0 : F (0,1)≠0) (G0 : G (0,1)≠0) (N : ¬∃ c : ℝ,G=c•F)
    (L : ∀ v : SpaceModel,fderiv ℝ lo p v= -F (v,0)/F (0,1))
    (U : ∀ v : SpaceModel,fderiv ℝ hi p v= -G (v,0)/G (0,1)) :
    fderiv ℝ (hi-lo) p≠0 := by
  rw [(HD.hasFDerivAt.sub LD.hasFDerivAt).fderiv]
  exact actualS1_true_opposite_faces_produce_nonzero_signed_visible_gap_differential
    F G (fderiv ℝ lo p) (fderiv ℝ hi p) F0 G0 N L U

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_original_two_independent_covectors_stay_nonproportional_in_a_true_coordinate_change
#print axioms EMClassification.Tod4.actualS1_true_visible_boundary_gap_has_no_critical_point_at_its_original_corner
