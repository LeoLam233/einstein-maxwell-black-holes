import TOD2_REALIZATION_MP_ACTUAL_NATIVE_FULL_MAXWELL_R13
import Mathlib.Analysis.Analytic.Uniqueness

/-! Recheck on the original machine after its WSL reset. C30R §9.3, analytic continuation of the actual signed-collar
equations through r=0. The input at positive r is the same
signed metric and Faraday, not a model-substituted residual. -/
namespace EMClassification
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem original_signed_analytic_row_continues_from_physical_exterior
    (f:ℝ→ℝ) (ρ:ℝ) (r0:0<ρ)
    (smooth:AnalyticOnNhd ℝ f (Ioo (-ρ) ρ))
    (exterior:∀r∈Ioo (0:ℝ) ρ,f r=0) :
    ∀r∈Ioo (-ρ) ρ,f r=0 := by
  let q := ρ/2
  have q0 : 0<q := half_pos r0
  have q1 : q<ρ := by unfold q;linarith only [r0]
  have mem : q∈Ioo (-ρ) ρ := ⟨by linarith only [r0,q0],q1⟩
  have w : ∀ᶠ r in 𝓝 q,r∈Ioo (0:ℝ) ρ := Ioo_mem_nhds q0 q1
  have eventually : f=ᶠ[𝓝 q] (fun _=>0) := w.mono (fun r hr=>exterior r hr)
  let z : ℝ→ℝ := fun _=>0
  have az : AnalyticOnNhd ℝ z (Ioo (-ρ) ρ) := fun _ _=>analyticAt_const
  exact smooth.eqOn_of_preconnected_of_eventuallyEq az (convex_Ioo _ _).isPreconnected mem eventually

theorem original_signed_analytic_full_physical_equations_continue
    (g F:Cov2) (line:ℝ→SpaceTimeModel) (ρ:ℝ) (r0:0<ρ)
    (Ric:∀i j:Ix4,AnalyticOnNhd ℝ
      (fun r=>ricci g (line r) i j-2*emStress g F (line r) i j) (Ioo (-ρ) ρ))
    (clos:∀i j k:Ix4,AnalyticOnNhd ℝ
      (fun r=>exteriorDerivative F (line r) i j k) (Ioo (-ρ) ρ))
    (dual:∀i j k:Ix4,AnalyticOnNhd ℝ
      (fun r=>exteriorDerivative (hodgeTwo g F) (line r) i j k) (Ioo (-ρ) ρ))
    (physical:∀r∈Ioo (0:ℝ) ρ,EinsteinMaxwellAt g F (line r)) :
    ∀r∈Ioo (-ρ) ρ,EinsteinMaxwellAt g F (line r) := by
  intro r hr
  refine ⟨fun i j=>?_,fun i j k=>?_,fun i j k=>?_⟩
  · exact sub_eq_zero.mp (original_signed_analytic_row_continues_from_physical_exterior _ _ r0
      (Ric i j) (fun s hs=>sub_eq_zero.mpr ((physical s hs).1 i j)) r hr)
  · exact original_signed_analytic_row_continues_from_physical_exterior _ _ r0
      (clos i j k) (fun s hs=>(physical s hs).2.1 i j k) r hr
  · exact original_signed_analytic_row_continues_from_physical_exterior _ _ r0
      (dual i j k) (fun s hs=>(physical s hs).2.2 i j k) r hr

end
end EMClassification
#print axioms EMClassification.original_signed_analytic_row_continues_from_physical_exterior
#print axioms EMClassification.original_signed_analytic_full_physical_equations_continue
