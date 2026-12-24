import GEODESIC_PATH_NEMYTSKII_C2_R4
import GEODESIC_ACTUAL_PATH_RESIDUAL_LOCAL_SOLVE_R2
import GEODESIC_ACTUAL_VOLTERRA_SMALL_BOX_R3

open Set
namespace EMClassification.GeodesicPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ProperSpace E] [CompleteSpace E]

/-- Solve the genuinely fixed-box integral equation of a CÂ² phase
map about a fixed equilibrium. Both time signs use one box; smallness
is paid by the exact derivative at this same equilibrium, not by a
global Lipschitz assumption or a prescribed geodesic solver. -/
theorem actualGeodesicPhase_localSolve_fixedBox
    (f : E → E) (hf : ContDiff ℝ (1+1) f)
    (p : E) (hp : f p = 0) :
    ∃ (T : ℝ) (hT : 0 < T) (U : Set E),
      IsOpen U ∧ p ∈ U ∧
      ∃ sol : E → C(TimeBox T,E),
        sol p = ContinuousMap.const _ p ∧
        ContDiffAt ℝ (1+1) sol p ∧
        ∀ x ∈ U, sol x = ContinuousMap.const _ x +
          pathPrimitiveCLM T hT.le (pathPostcompose f hf.continuous (sol x)) := by
  obtain ⟨hdf,_,hf1⟩ := contDiff_succ_iff_fderiv.mp hf
  let A := fderiv ℝ f p
  obtain ⟨T,hT,hsmall⟩ := actualVolterra_small_box A
  let B := C(TimeBox T,E)
  let K : E →L[ℝ] B := ContinuousLinearMap.const ℝ (TimeBox T)
  let J : B →L[ℝ] B := pathPrimitiveCLM T hT.le
  let S : B → B := pathPostcompose f hf.continuous
  let u : B := ContinuousMap.const _ p
  let D : B →L[ℝ] B := pointwiseAction (ContinuousMap.const _ A)
  have hS : HasFDerivAt S D u := by
    have h := pathPostcompose_hasFDerivAt_of_continuousDerivative f hf.continuous
      hdf hf1.continuous u
    exact h
  have hSu : S u = 0 := by
    ext t
    exact hp
  have hseed : u = K p + J (S u) := by rw [hSu,map_zero,add_zero]; rfl
  have hC : ContDiff ℝ (1+1) S := pathPostcompose_contDiff_two f hf
  have hR := (actualPathResidual_contDiff K J S hC).contDiffAt (x := (p,u))
  obtain ⟨U,hU,hpU,sol,hsol,hCsol,hEq⟩ :=
    actualPathResidual_localSolve K J S p u D (n:=1+1) (by decide) hseed hS hsmall hR
  exact ⟨T,hT,U,hU,hpU,sol,hsol,hCsol,hEq⟩

end EMClassification.GeodesicPath

#print axioms EMClassification.GeodesicPath.actualGeodesicPhase_localSolve_fixedBox
