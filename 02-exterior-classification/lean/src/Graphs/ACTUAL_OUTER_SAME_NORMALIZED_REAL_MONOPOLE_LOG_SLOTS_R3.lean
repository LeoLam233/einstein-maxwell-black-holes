import TOD4_GRAPH_ACTUAL_OUTER_SAME_NORMALIZED_REAL_SLOT_FINITE_WORDS
import TOD4_GRAPH_ACTUAL_OUTER_COMPLEX_FRECHET_FROM_SAME_NATIVE_WORDS_R2

open Set Filter Function Metric
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic
noncomputable section

set_option maxHeartbeats 1250000 in
/-- A real physical slot with one native monopole and its true
all-word logarithmic remainder gives a uniform normalized jet
budget on the standard annular ball. No independent symbols
for derivatives of the monopole or residual are introduced. -/
theorem actualOuter_same_normalized_physical_monopole_and_log_remainder_uniform_words
    (f : SpaceModel→ℝ) (μ S : ℝ) (N : ℕ)
    (FS : ContDiffOn ℝ ∞ f (restActualExteriorOpen S))
    (R : ∀ I : List Ix3,restActualOrdinaryLogRate
      (restTrueCartesianIterated I (fun z=>f z-restActualPureMonopole μ z)) (I.length+2)) :
    ∃ T≥2,∃ D≥0,∀ x : SpaceModel,T<‖x‖→∀ y∈ball (0:SpaceModel) 2,∀ I : List Ix3,I.length≤N→
      |restTrueCartesianIterated I (fun z=>‖x‖*f (actualGraphOuterDilation x (‖x‖/4) z)) y|≤D := by
  let g := restActualPureMonopole μ
  let w := fun z=>f z-g z
  obtain ⟨R₀,R2,B,B0,W⟩ := actualOuter_finitely_many_original_cartesian_words_have_one_log_budget
    w N 2 (fun I _=>R I)
  obtain ⟨A,A0,M⟩ := actualOuter_same_scaled_radial_monopole_has_uniform_physical_words μ N
  let R' := max R₀ S
  have HR : 2≤R' := R2.trans (le_max_left _ _)
  let O := restActualExteriorOpen R'
  let U := ball (0:SpaceModel) 2
  have Uo : IsOpen U := isOpen_ball
  have regF : ContDiffOn ℝ ∞ f O := FS.mono (fun x X=>show S<‖x‖ from
    (le_max_right R₀ S).trans_lt (show R'<‖x‖ from X))
  have regG : ContDiffOn ℝ ∞ g O :=
    fun x X=>(rest_actual_pole_smooth_on_nonzero μ x (norm_pos_iff.mp
      ((by norm_num : (0:ℝ)<2).trans_le (HR.trans X.le)))).contDiffWithinAt
  have regW : ContDiffOn ℝ ∞ w O := regF.sub regG
  have B' (I : List Ix3) (I₀ : I.length≤N) (z : SpaceModel) (Z : R'<‖z‖) :=
    W I I₀ z ((le_max_left _ _).trans_lt Z)
  refine ⟨2*R',by linarith only [HR],A+(2:ℝ)^(N+3)*B,by positivity,fun x X y Y I IL=>?_⟩
  let r := ‖x‖
  let p := actualGraphOuterDilation x (r/4)
  have r0 : 0<r := by change 2*R'<r at X; linarith only [X,HR]
  have pO : MapsTo p U O := fun z Z=>by
    change R'<‖p z‖
    change 2*R'<r at X
    have L : r/2≤‖p z‖ := (rest_actual_outer_affine_annulus_comparability x z r0 Z).1
    linarith only [X,L]
  have PC : ContDiffOn ℝ ∞ p U := by
    exact (contDiff_const.add (contDiff_id.const_smul (r/4))).contDiffOn
  let a := fun z=>r*g (p z)
  let b := fun z=>r*w (p z)
  have AS : ContDiffOn ℝ ∞ a U := contDiffOn_const.mul (regG.comp PC pO)
  have BS : ContDiffOn ℝ ∞ b U := contDiffOn_const.mul (regW.comp PC pO)
  have AB : (fun z=>r*f (p z))=(fun z=>a z+b z) := by
    funext z
    change r*f (p z)=r*g (p z)+r*(f (p z)-g (p z))
    ring
  change |restTrueCartesianIterated I (fun z=>r*f (p z)) y|≤_
  rw [AB,rest_actual_repeated_Cartesian_add_open U Uo a b AS BS I Y]
  have A' : |restTrueCartesianIterated I a y|≤A := by
    rw [actualOuter_rest_original_cartesian_words_are_same_words]
    exact M x (norm_pos_iff.mp r0) y Y I IL
  have D' : |restTrueCartesianIterated I b y|≤(2:ℝ)^(N+3)*B := by
    rw [actualOuter_rest_original_cartesian_words_are_same_words]
    exact actualOuter_same_normalized_log_remainder_has_uniform_native_words w N R' B HR B0 B' regW x y Y X I IL
  exact (abs_add_le ..).trans (add_le_add A' D')

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_normalized_physical_monopole_and_log_remainder_uniform_words

