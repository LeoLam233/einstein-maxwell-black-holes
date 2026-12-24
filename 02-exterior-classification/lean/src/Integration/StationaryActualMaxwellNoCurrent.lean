import TOD4_KOMAR_DENSITY_DIVERGENCE_R3
import TOD4_LEVI_TABLE_R3
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The actual target Maxwell closure d⋆B=0 gives all four
raised-column divergence equations, not just one contracted
scalar. This is the real source B=2 Re ℱ'_2 seen by stationary
Ricci L3119. -/
namespace EMClassification.Tod3.StationaryRicci
open Filter
open scoped BigOperators Topology
noncomputable section
open Tod4 Tod4.LeviTable

theorem actual_epsilon_divergence_detects_each_slot
    (ρ : ℝ) (hρ : 0<ρ) (v : Ix4→ℝ)
    (h : ∀ i j k, (∑ c : Ix4,leviCivita c i j k*(ρ*v c))=0) (c : Ix4) :
    v c=0 := by
  have H0 := h 1 2 3
  have H1 := h 0 2 3
  have H2 := h 0 1 3
  have H3 := h 0 1 2
  norm_num [Fin.sum_univ_succ,eps_eq01,eps_eq02,eps_eq03,eps0123] at H0
  norm_num [Fin.sum_univ_succ,eps_eq01,eps_eq02,eps_eq03,eps1023] at H1
  norm_num [Fin.sum_univ_succ,eps_eq01,eps_eq02,eps_eq03,eps2013] at H2
  norm_num [Fin.sum_univ_succ,eps_eq01,eps_eq02,eps_eq03,eps3012] at H3
  fin_cases c
  · exact H0.resolve_left hρ.ne'
  · exact H1.resolve_left hρ.ne'
  · exact H2.resolve_left hρ.ne'
  · exact H3.resolve_left hρ.ne'

theorem actual_Maxwell_raised_columns_zero
    (g B : Cov2) (x : SpaceTimeModel)
    (hG : MetricJetAt g x) (hsym : (g x).transpose=g x)
    (hx : (g x).det<0) (hneg : ∀ᶠ y in 𝓝 x,(g y).det<0)
    (hRaise : ∀ a b,DifferentiableAt ℝ (fun y=>raiseTwo g B y a b) x)
    (hSkew : ∀ᶠ y in 𝓝 x,∀ a b,raiseTwo g B y a b= -raiseTwo g B y b a)
    (hMaxwell : ∀ i j k,exteriorDerivative (hodgeTwo g B) x i j k=0) (c : Ix4) :
    chartVectorDivergence g (raisedColumn g B c) x=0 := by
  have hρ : 0<chartVolumeDensity g x := by
    unfold chartVolumeDensity
    exact Real.sqrt_pos.mpr (abs_pos.mpr hx.ne)
  refine actual_epsilon_divergence_detects_each_slot _ hρ (fun b=>chartVectorDivergence g (raisedColumn g B b) x) ?_ c
  intro i j k
  have h := hMaxwell i j k
  rw [komar_chart_dstar_weighted g B x i j k hG hsym hx hneg hRaise hSkew] at h
  exact neg_eq_zero.mp h

#print axioms actual_epsilon_divergence_detects_each_slot
#print axioms actual_Maxwell_raised_columns_zero
end
end EMClassification.Tod3.StationaryRicci

