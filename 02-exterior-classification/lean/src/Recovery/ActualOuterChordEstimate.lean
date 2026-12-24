import integration_tod3.RecoveryActualOuterChord
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Uniform quantitative angular transport in the true exterior.
The two chords stay outside one quarter of the starting radius. -/
namespace EMClassification.Tod3.Recovery
open Set Filter
open scoped Topology BigOperators
noncomputable section

theorem actual_recovery_end_axis_norm (i : Ix3) : ‖endUnitAxis i‖=1 := by
  have N : ‖endUnitAxis i‖^2=1 := by
    have E (j : Ix3) : endUnitAxis i j=if i=j then (1:ℝ) else 0 := rfl
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [E,ite_pow,pow_two,one_mul,mul_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [Ne.symm h]
    · simp
  nlinarith only [N,norm_nonneg (endUnitAxis i)]

set_option maxHeartbeats 1400000 in
theorem actual_recovery_outer_shell_compare {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SpaceModel→E) {r M : ℝ} (r0 : 0≤r) (M0 : 0≤M)
    (D : ∀ z,r/4≤‖z‖→DifferentiableAt ℝ f z)
    (B : ∀ z,r/4≤‖z‖→‖fderiv ℝ f z‖≤M)
    (v w : SpaceModel) (V : ‖v‖=1) (W : ‖w‖=1) :
    ‖f (r • v)-f (r • w)‖≤4*r*M := by
  obtain ⟨j,jv,jw⟩ := actual_outer_two_unit_vectors_have_shared_axis v w V W
  let q := r • endUnitAxis j
  have far (u : SpaceModel) (U : ‖u‖=1) (ju : |u j|≤(3/4:ℝ)) :
      ‖f (r • u)-f q‖≤2*r*M := by
    let S := segment ℝ (r • u) q
    have m (z : SpaceModel) (hz : z∈S) : r/4≤‖z‖ :=
      actual_outer_cartesian_chord_segment_stays_far u U j ju r r0 z hz
    have cv : Convex ℝ S := convex_segment (𝕜:=ℝ) (r • u) q
    have ds : ∀ z∈S,DifferentiableAt ℝ f z := fun z hz=>D z (m z hz)
    have bs : ∀ z∈S,‖fderiv ℝ f z‖≤M := fun z hz=>B z (m z hz)
    have hs : r • u∈S := left_mem_segment ℝ _ _
    have ht : q∈S := right_mem_segment ℝ _ _
    have T : ‖f q-f (r • u)‖≤M*‖q-r • u‖ :=
      cv.norm_image_sub_le_of_norm_fderiv_le ds bs hs ht
    have e : ‖q-r • u‖≤2*r := by
      refine (norm_sub_le q (r • u)).trans ?_
      rw [show ‖q‖=r by change ‖r • endUnitAxis j‖=r; rw [norm_smul,Real.norm_of_nonneg r0,actual_recovery_end_axis_norm,mul_one],
        norm_smul,Real.norm_of_nonneg r0,U,mul_one]
      linarith
    rw [norm_sub_rev] at T
    exact T.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left e M0)
  calc
    _≤‖f (r • v)-f q‖+‖f q-f (r • w)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _≤2*r*M+2*r*M := add_le_add (far v V jv) (by rw [norm_sub_rev]; exact far w W jw)
    _=_ := by ring

theorem actual_recovery_outer_shell_five_halves {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SpaceModel→E) {r R C : ℝ} (R0 : 0<R) (rR : 4*R<r) (C0 : 0≤C)
    (D : ∀ z,R<‖z‖→DifferentiableAt ℝ f z)
    (B : ∀ z,R<‖z‖→‖fderiv ℝ f z‖≤C*‖z‖^(-(5/2):ℝ))
    (v w : SpaceModel) (V : ‖v‖=1) (W : ‖w‖=1) :
    ‖f (r • v)-f (r • w)‖≤(4*C*(4:ℝ)^(5/2:ℝ))*r^(-(3/2):ℝ) := by
  have r0 : 0<r := by linarith only [R0,rR]
  have rr : R<r/4 := by linarith only [rR]
  have C' : 0≤C*(r/4)^(-(5/2):ℝ) := mul_nonneg C0 (Real.rpow_nonneg (by positivity) _)
  have Q := actual_recovery_outer_shell_compare f r0.le C'
    (fun z hz=>D z (rr.trans_le hz)) (fun z hz=>(B z (rr.trans_le hz)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hz (by norm_num)) C0))
    v w V W
  refine Q.trans_eq ?_
  rw [Real.div_rpow r0.le (by norm_num),Real.rpow_neg (by norm_num : 0≤(4:ℝ))]
  have E : r*r^(-(5/2):ℝ)=r^(-(3/2):ℝ) := by
    calc
      _=r^(1:ℝ)*r^(-(5/2):ℝ) := congrArg (fun z=>z*r^(-(5/2):ℝ)) (Real.rpow_one r).symm
      _=r^((1:ℝ)+(-(5/2):ℝ)) := (Real.rpow_add r0 _ _).symm
      _=_ := by congr 1; norm_num
  rw [div_inv_eq_mul,←E]
  ring

#print axioms actual_recovery_end_axis_norm
#print axioms actual_recovery_outer_shell_compare
#print axioms actual_recovery_outer_shell_five_halves
end
end EMClassification.Tod3.Recovery
