import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Pseudo.Basic
/-! Independent narrow replay of tod-2's finite-radius Cauchy step,
   so the original potential limit does not depend on the full Killing transport. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section
theorem radial_power_limit_of_finite_variation {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : ℝ→F) (R α A : ℝ) (ha : 0<α)
    (vary : ∀ r u : ℝ, R ≤ r → r ≤ u → ‖L r-L u‖≤A*r^(-α)) :
    ∃ limL : F,Tendsto L atTop (𝓝 limL) ∧ ∀ r : ℝ, R ≤ r → ‖L r-limL‖≤A*r^(-α) := by
  have t₀ : Tendsto (fun r:ℝ=>A*r^(-α)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (_root_.tendsto_rpow_neg_atTop ha)
  have C : Cauchy (Filter.map L atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε hε
    have Q : ∀ᶠ r:ℝ in atTop,A*r^(-α)<ε := t₀.eventually (Iio_mem_nhds hε)
    obtain ⟨r,hr⟩ := eventually_atTop.mp Q
    let z := max R r
    let U := Set.range (fun x:{t:ℝ//z≤t}=>L x.val)
    refine ⟨U,?_,?_⟩
    · change ∀ᶠ x:ℝ in atTop,L x∈U
      filter_upwards [eventually_ge_atTop z] with x hx
      exact ⟨⟨x,hx⟩,rfl⟩
    · rintro v ⟨x,rfl⟩ w ⟨y,rfl⟩
      rcases le_total x.val y.val with h|h
      · rw [dist_eq_norm]
        exact (vary x.val y.val ((le_max_left _ _).trans x.property) h).trans_lt
          (hr x.val ((le_max_right _ _).trans x.property))
      · rw [dist_comm,dist_eq_norm]
        exact (vary y.val x.val ((le_max_left _ _).trans y.property) h).trans_lt
          (hr y.val ((le_max_right _ _).trans y.property))
  obtain ⟨l,hl⟩ := cauchy_map_iff_exists_tendsto.mp C
  refine ⟨l,hl,fun r h=>?_⟩
  have Y : Tendsto (fun u=>‖L r-L u‖) atTop (𝓝 ‖L r-l‖) :=
    (tendsto_const_nhds.sub hl).norm
  exact le_of_tendsto Y ((eventually_ge_atTop r).mono (fun u hu=>vary r u h hu))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.radial_power_limit_of_finite_variation
