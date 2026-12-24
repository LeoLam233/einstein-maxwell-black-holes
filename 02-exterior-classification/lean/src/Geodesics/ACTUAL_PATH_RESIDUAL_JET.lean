import GEODESIC_ACTUAL_PATH_OPERATORS_R4
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace EMClassification.GeodesicPath

variable {P B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- This residual keeps the same initial-value parameter, the actual
constant-path operator and the same fixed-box Volterra primitive. -/
def actualPathResidual (K : P →L[ℝ] B) (J : B →L[ℝ] B) (S : B → B)
    (y : P × B) : P × B :=
  (y.1,y.2-K y.1-J (S y.2))

/-- The inverse-function input for the genuine path residual, with the
exact derivative equivalence from the Neumann inverse. -/
theorem actualPathResidual_hasFDerivAt
    (K : P →L[ℝ] B) (J : B →L[ℝ] B) (S : B → B)
    (p : P) (u : B) (A : B →L[ℝ] B)
    (hS : HasFDerivAt S A u) (hsmall : ‖J.comp A‖ < 1) :
    HasFDerivAt (actualPathResidual K J S)
      (preservedInitialBlock (oneSubVolterra (J.comp A) hsmall) K).toContinuousLinearMap (p,u) := by
  let F := ContinuousLinearMap.fst ℝ P B
  let G := ContinuousLinearMap.snd ℝ P B
  have hf : HasFDerivAt (fun y : P × B => y.1) F (p,u) := F.hasFDerivAt
  have hg : HasFDerivAt (fun y : P × B => y.2) G (p,u) := G.hasFDerivAt
  have hk : HasFDerivAt (fun y : P × B => K y.1) (K.comp F) (p,u) :=
    K.hasFDerivAt.comp (p,u) hf
  have hs : HasFDerivAt (fun y : P × B => S y.2) (A.comp G) (p,u) :=
    hS.comp (p,u) hg
  have hj : HasFDerivAt (fun y : P × B => J (S y.2)) (J.comp (A.comp G)) (p,u) :=
    J.hasFDerivAt.comp (p,u) hs
  have h := hf.prodMk ((hg.sub hk).sub hj)
  have he : F.prod (G-K.comp F-J.comp (A.comp G)) =
      (preservedInitialBlock (oneSubVolterra (J.comp A) hsmall) K).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro y
    apply Prod.ext
    · rfl
    · change y.2-K y.1-J (A y.2) =
        oneSubVolterra (J.comp A) hsmall y.2-K y.1
      rw [oneSubVolterra_apply]
      change y.2-K y.1-J (A y.2) = y.2-J (A y.2)-K y.1
      abel
  rw [←he]
  exact h

omit [CompleteSpace B] in
/-- Smoothness of the actual initial-data-preserving residual is
inherited from the genuine superposition on the same fixed time box. -/
theorem actualPathResidual_contDiff
    (K : P →L[ℝ] B) (J : B →L[ℝ] B) (S : B → B)
    (hS : ContDiff ℝ (1+1) S) :
    ContDiff ℝ (1+1) (actualPathResidual K J S) := by
  have hf : ContDiff ℝ (1+1) (Prod.fst : P × B → P) := contDiff_fst
  have hg : ContDiff ℝ (1+1) (Prod.snd : P × B → B) := contDiff_snd
  exact hf.prodMk ((hg.sub (K.contDiff.comp hf)).sub (J.contDiff.comp (hS.comp hg)))

end EMClassification.GeodesicPath

#print axioms EMClassification.GeodesicPath.actualPathResidual_hasFDerivAt
#print axioms EMClassification.GeodesicPath.actualPathResidual_contDiff
