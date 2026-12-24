import TOD2_NORM_HARMONIC_ACTUAL_GLOBAL_ORBIT_SHEAR_R3
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The already-existing global inverse of the small spatial shear is
the local smooth inverse at each point, not another chosen solution.
The same full real time coordinate remains a literal orbit shift. -/
namespace EMClassification
open Set Filter Function Metric
open scoped Topology NNReal ContDiff
noncomputable section
set_option autoImplicit false

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem norm_actual_unit_plus_small_real_operator
    (B:E→L[ℝ]E) (B1:‖B‖<1) :
    ∃L:E≃L[ℝ]E,(L:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E+B := by
  let A := ContinuousLinearMap.id ℝ E+B
  have I : Injective A := by
    intro x y H
    have N : A (x-y)=0 := by rw [map_sub,H,sub_self]
    have R : x-y+B (x-y)=0 := N
    have S : x-y= -B (x-y) := calc
      _=(x-y+B (x-y))-B (x-y) := by abel
      _=_ := by rw [R,zero_sub]
    have T := B.le_opNorm (x-y)
    have V : ‖x-y‖=‖B (x-y)‖ := (congrArg norm S).trans (norm_neg _)
    rw [←V] at T
    exact sub_eq_zero.mp (norm_eq_zero.mp (by
      by_contra! Q
      have Nz : 0<‖x-y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm Q)
      nlinarith only [T,mul_pos (sub_pos.mpr B1) Nz]))
  have J : Injective A.toLinearMap := I
  have Q : Surjective A.toLinearMap := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=A.toLinearMap) rfl).mp J
  let L := (LinearEquiv.ofBijective A.toLinearMap ⟨J,Q⟩).toContinuousLinearEquiv
  refine ⟨L,?_⟩
  ext x
  rfl

theorem norm_actual_rest_spatial_same_inverse_smooth
    (u:E→E) (q:ℝ≥0) (q1:q<1) (L:LipschitzWith q u)
    (U:ContDiff ℝ ∞ u) (D:∀x,‖fderiv ℝ u x‖<1) :
    ContDiff ℝ ∞ (normActualRestSpatialInverse u q q1 L) := by
  let j := normActualRestSpatialInverse u q q1 L
  let f := fun x:E=>x+u x
  have F : ContDiff ℝ ∞ f := contDiff_id.add U
  have inv := norm_actual_rest_spatial_inverse_two_exact_identities u q q1 L
  have right (y:E) : f (j y)=y := inv.1 y
  have left (x:E) : j (f x)=x := inv.2 x
  have inj : Injective f := fun v w h=>(left v).symm.trans ((congrArg j h).trans (left w))
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨A,Ae⟩ := norm_actual_unit_plus_small_real_operator (fderiv ℝ u (j y)) (D (j y))
  have d : HasFDerivAt f (A:E→L[ℝ]E) (j y) := by
    rw [Ae]
    exact (hasFDerivAt_id (j y)).add ((U.differentiable (by simp) (j y)).hasFDerivAt)
  have Fp := F.contDiffAt (x:=j y)
  have C := Fp.to_localInverse d (by simp)
  have Rg := (Fp.hasStrictFDerivAt' d (by simp)).eventually_right_inverse
  rw [right y] at C Rg
  have E : j=ᶠ[𝓝 y] Fp.localInverse d (by simp) :=
    Filter.Eventually.mono Rg (fun z hz=>inj ((right z).trans hz.symm))
  exact C.congr_of_eventuallyEq E

theorem norm_actual_rest_complete_shear_both_smooth
    (u:E→E) (a:E→ℝ) (q:ℝ≥0) (q1:q<1) (L:LipschitzWith q u)
    (U:ContDiff ℝ ∞ u) (A:ContDiff ℝ ∞ a) (D:∀x,‖fderiv ℝ u x‖<1) :
    let h := normActualRestOrbitShear u a q q1 L A.continuous
    ContDiff ℝ ∞ (h:ℝ×E→ℝ×E) ∧ ContDiff ℝ ∞ (h.symm:ℝ×E→ℝ×E) := by
  let j := normActualRestSpatialInverse u q q1 L
  have J : ContDiff ℝ ∞ j := norm_actual_rest_spatial_same_inverse_smooth u q q1 L U D
  have Js : ContDiff ℝ ∞ (fun p:ℝ×E=>j p.2) := J.comp contDiff_snd
  refine ⟨?_,?_⟩
  · change ContDiff ℝ ∞ (fun p:ℝ×E=>(p.1+a p.2,p.2+u p.2))
    exact (contDiff_fst.add (A.comp contDiff_snd)).prodMk (contDiff_snd.add (U.comp contDiff_snd))
  · change ContDiff ℝ ∞ (fun p:ℝ×E=>(p.1-a (j p.2),j p.2))
    exact (contDiff_fst.sub (A.comp Js)).prodMk Js

end
end EMClassification
#print axioms EMClassification.norm_actual_unit_plus_small_real_operator
#print axioms EMClassification.norm_actual_rest_spatial_same_inverse_smooth
#print axioms EMClassification.norm_actual_rest_complete_shear_both_smooth
