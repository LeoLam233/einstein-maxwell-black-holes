import TOD4_S1_ACTUAL_EXISTING_ROOM_INVERSE_FROM_NATIVE_JET
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- At an invertible native jet, use the same physical map on one
open neighborhood where its ordinary derivative remains invertible.
The existing inverse (not new local choices) is C∞ throughout the
common target. -/
theorem actualS1_existing_room_inverse_is_smooth_on_one_open_target
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    (e : OpenPartialHomeomorph E E) (x : E) (X : x∈e.source)
    (O : Set E) (Oo : IsOpen O) (xO : x∈O) (S : ContDiffOn ℝ ∞ e O)
    (J : E≃L[ℝ]E) (D : HasFDerivAt e J.toContinuousLinearMap x) :
    ∃ W : Set E,IsOpen W ∧ e x∈W ∧ W⊆e.target ∧
      ContDiffOn ℝ ∞ e.symm W := by
  let A : E→E→L[ℝ]E := fun y=>J.symm.toContinuousLinearMap.comp (fderiv ℝ e y)-
    ContinuousLinearMap.id ℝ E
  have F : ContinuousOn (fderiv ℝ e) O :=
    (S.fderiv_of_isOpen Oo (m:=0) (by simp)).continuousOn
  let P := ContinuousLinearMap.compL ℝ E E E J.symm.toContinuousLinearMap
  have C : ContinuousOn (fun y=>‖A y‖) O :=
    ((P.continuous.comp_continuousOn F).sub continuousOn_const).norm
  have Z : A x=0 := by
    rw [show A x=J.symm.toContinuousLinearMap.comp (fderiv ℝ e x)-ContinuousLinearMap.id ℝ E from rfl,D.fderiv]
    apply ContinuousLinearMap.ext
    intro w
    change J.symm (J w)-w=0
    rw [J.symm_apply_apply,sub_self]
  let U := (O∩e.source)∩{y|‖A y‖<1}
  have Uo : IsOpen U := by
    have R : IsOpen (O∩{y|‖A y‖<1}) :=
      C.isOpen_inter_preimage Oo isOpen_Iio
    rw [show U=(O∩{y|‖A y‖<1})∩e.source from by ext; simp only [U,mem_inter_iff]; tauto]
    exact R.inter e.open_source
  have xU : x∈U := ⟨⟨xO,X⟩,by change ‖A x‖<1; rw [Z,norm_zero]; exact zero_lt_one⟩
  let W := e '' U
  have Usub : U⊆e.source := fun _ h=>h.1.2
  refine ⟨W,e.isOpen_image_of_subset_source Uo Usub,⟨x,xU,rfl⟩,
    (fun _ h=>by obtain ⟨y,Y,rfl⟩:=h; exact e.map_source (Usub Y)),?_⟩
  intro z ZW
  obtain ⟨y,Y,rfl⟩ := ZW
  have S' := S.contDiffAt (Oo.mem_nhds Y.1.1)
  let j := fderiv ℝ e y
  have jD : HasFDerivAt e j y := (S'.differentiableAt (by simp)).hasFDerivAt
  have k (a : E) (H : j a=0) : a=0 := by
    by_contra N
    have R := (A y).le_opNorm a
    have P : A y a= -a := by
      change J.symm (j a)-a= -a
      rw [H,J.symm.map_zero,zero_sub]
    rw [P,norm_neg] at R
    exact (not_lt_of_ge R) ((mul_lt_mul_of_pos_right Y.2 (norm_pos_iff.mpr N)).trans_eq (one_mul _))
  have ji : Injective j := by
    intro a b H
    exact sub_eq_zero.mp (k _ (by rw [map_sub,H,sub_self]))
  have js : Surjective j :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=j.toLinearMap) rfl).mp ji
  let Q : E≃L[ℝ]E := (LinearEquiv.ofBijective j.toLinearMap ⟨ji,js⟩).toContinuousLinearEquiv
  exact (actualS1_existing_room_inverse_is_smooth_from_same_forward_jet e y (Usub Y) S' Q jD).contDiffWithinAt

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_existing_room_inverse_is_smooth_on_one_open_target
