import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TOD6_HORIZON_GENERATOR_PHASE_LOCAL_SOLVE_SMOOTH_R4
import GEODESIC_ACTUAL_FIXED_BOX_STAYS_IN_CORE

open Set Filter Metric
open scoped Topology ContDiff
namespace EMClassification.GeodesicPath
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]

/-- Local original integral dynamics for an arbitrary smooth stationary
seed. The cutoff is confined throughout the whole two-sided actual
family; terminal evaluation is smooth on the same open launch domain. -/
theorem generator_actual_smooth_ode_on_open_equilibrium
    (V : E → E) {U : Set E} (hU : IsOpen U) (hV : ContDiffOn ℝ ∞ V U)
    {p : E} (hp : p ∈ U) (h0 : V p = 0) :
    ∃ (T : ℝ) (_hT : 0 < T) (O : Set E),
      IsOpen O ∧ p ∈ O ∧ ∃ sol : E → C(TimeBox T,E),
        (∀ q ∈ O, ContDiffAt ℝ ∞ sol q) ∧
        (∀ t : TimeBox T, sol p t = p) ∧
        ∀ q ∈ O, ∃ c : ℝ → E, c 0 = q ∧
          (∀ t : TimeBox T, c t.val = sol q t) ∧
          ∀ t ∈ Icc (-T) T, c t ∈ U ∧ HasDerivAt c (V (c t)) t := by
  obtain ⟨r,hr,hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hp)
  let b : ContDiffBump p := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let f := fun q => b q • V q
  have hf : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact b.contDiff.contDiffAt.smul (hV.contDiffAt (hU.mem_nhds hx))
    · have hn : x ∉ closedBall p b.rOut := fun h => hx (hrU h)
      apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hn] with y hy
      change b y • V y = 0
      rw [b.zero_of_le_dist (le_of_not_ge (fun hh => hy (mem_closedBall.mpr hh))),zero_smul]
  have hCore (q : E) (hq : q ∈ closedBall p b.rIn) : f q = V q := by
    change b q • V q = V q
    rw [b.one_of_mem_closedBall hq,one_smul]
  have hf₀ : f p = 0 := (hCore p (mem_closedBall_self b.rIn_pos.le)).trans h0
  obtain ⟨T,hT,A,hA,hpA,sol,hsol,hreg,hEq⟩ :=
    actualGeodesicPhase_localSolve_fixedBox_smooth f hf p hf₀
  obtain ⟨O,hO,hpO,hOA,hstay⟩ := actualFixedBox_stays_in_core p b.rIn b.rIn_pos
    sol hsol (hreg _ hpA).continuousAt A hA hpA
  refine ⟨T,hT,O,hO,hpO,sol,fun q hq => hreg q (hOA hq),?_,?_⟩
  · intro t
    rw [hsol]
    rfl
  · intro q hq
    let F := pathPostcompose f hf.continuous (sol q)
    let c := fun t : ℝ => q + ∫ s in (0:ℝ)..t, clampPath T hT.le F s
    have hRead (t : TimeBox T) : c t.val = sol q t :=
      (congrArg (fun a : C(TimeBox T,E) => a t) (hEq q (hOA hq))).symm
    refine ⟨c,by simp [c],hRead,?_⟩
    intro t ht
    let τ : TimeBox T := ⟨t,ht⟩
    have hv : c t = sol q τ := hRead τ
    have hInside := hstay q hq τ
    have hmem : c t ∈ U := by
      rw [hv]
      exact hrU (closedBall_subset_closedBall b.rIn_lt_rOut.le hInside)
    refine ⟨hmem,?_⟩
    have hs : clampPath T hT.le F t = f (sol q τ) := by
      change F (clampTime T hT.le τ.val) = _
      rw [clampTime_eq_of_mem]
      rfl
    have hD := (pathPrimitive_hasDerivAt T hT.le F t).const_add q
    rw [hs,hCore _ hInside,← hv] at hD
    exact hD

end
end EMClassification.GeodesicPath
#print axioms EMClassification.GeodesicPath.generator_actual_smooth_ode_on_open_equilibrium