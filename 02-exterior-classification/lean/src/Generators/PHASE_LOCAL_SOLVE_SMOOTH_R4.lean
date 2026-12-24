import TOD2_WEDGE_ACTUAL_FIXED_SMOOTH_BOX_R3

open Set
open scoped Topology ContDiff
namespace EMClassification.GeodesicPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ProperSpace E] [CompleteSpace E]

/-- The common full-order path-space IFT, reused on the actual
geodesic and augmented geodesic/transport systems. -/
theorem actualGeodesicPhase_localSolve_fixedBox_smooth
    (f : E → E) (hf : ContDiff ℝ ∞ f)
    (p : E) (hp : f p = 0) :
    ∃ (T : ℝ) (hT : 0 < T) (U : Set E),
      IsOpen U ∧ p ∈ U ∧
      ∃ sol : E → C(TimeBox T,E),
        sol p = ContinuousMap.const _ p ∧
        (∀ x ∈ U, ContDiffAt ℝ ∞ sol x) ∧
        ∀ x ∈ U, sol x = ContinuousMap.const _ x +
          pathPrimitiveCLM T hT.le (pathPostcompose f hf.continuous (sol x)) := by
  obtain ⟨T,_,_,hT,_,_,_,_,U,hU,hpU,sol,hReg,hAt,hEq⟩ :=
    actualWedgePhase_fixedBox_smooth_comparison f hf p hp
  exact ⟨T,hT,U,hU,hpU,sol,hAt,(fun x hx => hReg.contDiffAt (hU.mem_nhds hx)),
    fun x hx => (hEq x hx).2⟩

end EMClassification.GeodesicPath
#print axioms EMClassification.GeodesicPath.actualGeodesicPhase_localSolve_fixedBox_smooth