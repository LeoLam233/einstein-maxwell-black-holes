import GEODESIC_ACTUAL_PATH_RESIDUAL_JET
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open Set
open scoped ContDiff
namespace EMClassification.GeodesicPath

variable {P B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- Solve the same fixed-box integral equation by the local inverse
of its initial-data-preserving residual. Only the actual prescribed
regularity of that residual is used. -/
theorem actualPathResidual_localSolve_continuous
    (K : P →L[ℝ] B) (J : B →L[ℝ] B) (S : B → B)
    (p : P) (u : B) (A : B →L[ℝ] B) {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hu : u = K p + J (S u))
    (hS : HasFDerivAt S A u) (hsmall : ‖J.comp A‖ < 1)
    (hF : ContDiffAt ℝ n (actualPathResidual K J S) (p,u)) :
    ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ ∃ solve : P → B,
      solve p = u ∧ ContDiffAt ℝ n solve p ∧ ContinuousOn solve U ∧
      ∀ x ∈ U, solve x = K x + J (S (solve x)) := by
  let F := actualPathResidual K J S
  have hDF := actualPathResidual_hasFDerivAt K J S p u A hS hsmall
  let e := hF.toOpenPartialHomeomorph F hDF hn
  let Z (x : P) : P × B := (x,0)
  let U : Set P := Z ⁻¹' e.target
  let sol (x : P) : B := (e.symm (Z x)).2
  have hzero : F (p,u) = Z p := by
    apply Prod.ext
    · rfl
    · change u-K p-J (S u) = 0
      calc
        u-K p-J (S u) = (K p+J (S u))-K p-J (S u) := congrArg (fun v => v-K p-J (S u)) hu
        _ = 0 := by abel
  have hmem : F (p,u) ∈ e.target := hF.image_mem_toOpenPartialHomeomorph_target hDF hn
  have hp : p ∈ U := by
    change Z p ∈ e.target
    exact hzero ▸ hmem
  have hZ : ContDiff ℝ n Z := contDiff_id.prodMk contDiff_const
  have hInv : ContDiffAt ℝ n e.symm (Z p) :=
    hzero ▸ hF.to_localInverse hDF hn
  have hInit : sol p = u := by
    change (e.symm (Z p)).2 = u
    rw [← hzero]
    exact congrArg Prod.snd (hF.localInverse_apply_image hDF hn)
  have hSmooth : ContDiffAt ℝ n sol p :=
    contDiff_snd.contDiffAt.comp p (hInv.comp p hZ.contDiffAt)
  have hCont : ContinuousOn sol U :=
    continuous_snd.comp_continuousOn (e.symm.continuousOn.comp hZ.continuous.continuousOn (fun _ hx=>hx))
  refine ⟨U,e.open_target.preimage hZ.continuous,hp,sol,hInit,hSmooth,hCont,?_⟩
  intro x hx
  have hres : F (e.symm (Z x)) = Z x := e.right_inv hx
  have hx1 : (e.symm (Z x)).1 = x := congrArg Prod.fst hres
  have hsnd := congrArg Prod.snd hres
  change sol x-K (e.symm (Z x)).1-J (S (sol x)) = 0 at hsnd
  rw [hx1] at hsnd
  exact ((sub_eq_iff_eq_add.mp (sub_eq_zero.mp hsnd))).trans (add_comm _ _)

end EMClassification.GeodesicPath

#print axioms EMClassification.GeodesicPath.actualPathResidual_localSolve_continuous
