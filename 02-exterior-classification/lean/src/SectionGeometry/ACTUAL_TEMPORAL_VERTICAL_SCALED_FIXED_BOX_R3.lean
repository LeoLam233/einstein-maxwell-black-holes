import TOD6_HORIZON_GENERATOR_PHASE_LOCAL_SOLVE_SMOOTH_R4
import GEODESIC_ACTUAL_CHART_IVP

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.Tod4
open GeodesicPath
noncomputable section

/-- Add a constant clock-scale parameter to the true auxiliary field.
At scale zero it is an equilibrium, so one fixed Volterra box gives
the whole nearby family through a single implicit-function proof. -/
theorem actualS1_true_vertical_scaled_fixed_box
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    (F : E→E) (Fs : ContDiff ℝ ∞ F) (q : E) :
    ∃ (T : ℝ), 0<T ∧ ∃ U : Set (ℝ×E), IsOpen U ∧ ((0:ℝ),q)∈U ∧
      ∃ arc : (ℝ×E)→ℝ→E,
        (∀ z∈U,arc z 0=z.2) ∧
        (∀ z∈U,∀ t∈Icc (-T) T,HasDerivAt (arc z) (z.1 • F (arc z t)) t) ∧
        ContDiffOn ℝ ∞ (fun z=>arc z T) U := by
  let f : (ℝ×E)→(ℝ×E) := fun z=>(0,z.1 • F z.2)
  have fs : ContDiff ℝ ∞ f :=
    contDiff_const.prodMk (contDiff_fst.smul (Fs.comp contDiff_snd))
  have qzero : f (0,q)=0 := by simp [f]
  obtain ⟨T,T0,U,Uo,qU,v,_,vC,V⟩ :=
    actualGeodesicPhase_localSolve_fixedBox_smooth f fs (0,q) qzero
  let integrand (z : ℝ×E) := pathPostcompose f fs.continuous (v z)
  let raw (z : ℝ×E) (t : ℝ) : ℝ×E :=
    z + ∫ s in (0:ℝ)..t,clampPath T T0.le (integrand z) s
  have rawEq (z : ℝ×E) (Z : z∈U) (t : TimeBox T) : raw z t.val = v z t :=
    (congrArg (fun x : C(TimeBox T,ℝ×E)=>x t) (V z Z)).symm
  let fst := ContinuousLinearMap.fst ℝ ℝ E
  have rawFst (z : ℝ×E) (t : ℝ) : (raw z t).1=z.1 := by
    change fst (z+∫ s in (0:ℝ)..t,clampPath T T0.le (integrand z) s)=z.1
    rw [map_add,←fst.intervalIntegral_comp_comm
      ((clampPath_continuous T T0.le (integrand z)).intervalIntegrable 0 t)]
    have H : (fun s=>fst (clampPath T T0.le (integrand z) s))= fun _ : ℝ=>(0:ℝ) := by
      funext s
      rfl
    rw [H,intervalIntegral.integral_const,smul_zero,add_zero]
    rfl
  let arc : (ℝ×E)→ℝ→E := fun z t=>(raw z t).2
  refine ⟨T,T0,U,Uo,qU,arc,?_,?_,?_⟩
  · intro z _
    simp [arc,raw]
  · intro z Z t tI
    let s : TimeBox T := ⟨t,tI⟩
    have A : HasDerivAt (raw z) (f (raw z t)) t := by
      have Q : clampPath T T0.le (integrand z) t=f (raw z t) := by
        rw [rawEq z Z s]
        change integrand z (clampTime T T0.le s.val)=_
        rw [clampTime_eq_of_mem]
        rfl
      rw [←Q]
      exact (pathPrimitive_hasDerivAt T T0.le (integrand z) t).const_add z
    let snd := ContinuousLinearMap.snd ℝ ℝ E
    have H := (snd.hasFDerivAt (x := raw z t)).comp_hasDerivAt t A
    change HasDerivAt (arc z) ((raw z t).1 • F (arc z t)) t at H
    rwa [rawFst] at H
  · let b : TimeBox T := ⟨T,neg_le_self T0.le,le_rfl⟩
    intro x X
    have R : (fun z=>arc z T)=ᶠ[𝓝 x] fun z=>(evaluatePathCLM b (v z)).2 :=
      (Uo.eventually_mem X).mono (fun z Z=>congrArg Prod.snd (rawEq z Z b))
    exact (((evaluatePathCLM b).contDiff.contDiffAt.comp x (vC x X)).snd
      |>.congr_of_eventuallyEq R).contDiffWithinAt

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_vertical_scaled_fixed_box
