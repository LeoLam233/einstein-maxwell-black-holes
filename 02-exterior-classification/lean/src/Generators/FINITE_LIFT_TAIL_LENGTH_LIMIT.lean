import Mathlib.Topology.MetricSpace.Cauchy
import TOD6_HORIZON_GENERATOR_FINITE_SCREEN_DISPLACEMENT

open Set Filter Metric
open scoped Topology
namespace EMClassification

/-- With finite length, the chart lift has a limit even when its chosen
tube has many overlapping inverse branches. The estimate concerns the
single already lifted curve and the original segment's length clock. -/
theorem horizon_generator_lift_limit_from_tail_length
    {X Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    {l : Filter X} [l.NeBot] (ψ : X → Y) (L : X → ℝ) (L₀ : ℝ)
    (hL : Tendsto L l (𝓝 L₀)) (C : ℝ) (hC : 0 ≤ C)
    (J : Set X) (hJ : J ∈ l)
    (hBound : ∀ s ∈ J, ∀ t ∈ J, dist (ψ s) (ψ t) ≤ C * |L s - L t|) :
    ∃ y, Tendsto ψ l (𝓝 y) := by
  have hc : Cauchy (Filter.map ψ l) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε hε
    let d := ε / (2 * (C+1))
    have hden : 0 < 2 * (C+1) := by positivity
    have hd : 0 < d := div_pos hε hden
    have hA : {s | dist (L s) L₀ < d} ∈ l :=
      hL.eventually (isOpen_ball.mem_nhds (mem_ball_self hd))
    let A := {s | dist (L s) L₀ < d} ∩ J
    refine ⟨ψ '' A, ?_, ?_⟩
    · change ψ ⁻¹' (ψ '' A) ∈ l
      exact mem_of_superset (inter_mem hA hJ) (fun s hs => ⟨s,hs,rfl⟩)
    · rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
      have hst : |L s - L t| < d+d := by
        have hl := dist_triangle (L s) L₀ (L t)
        rw [dist_comm L₀ (L t)] at hl
        rw [← Real.dist_eq]
        exact hl.trans_lt (add_lt_add hs.1 ht.1)
      have hprice : (d+d)*(C+1) = ε := by
        dsimp [d]
        field_simp
        ring
      have hd2 : 0 < d+d := add_pos hd hd
      calc
        dist (ψ s) (ψ t) ≤ C * |L s - L t| := hBound s hs.2 t ht.2
        _ ≤ C*(d+d) := mul_le_mul_of_nonneg_left hst.le hC
        _ < (d+d)*(C+1) := by nlinarith only [hd2]
        _ = ε := hprice
  exact CompleteSpace.complete hc

end EMClassification
#print axioms EMClassification.horizon_generator_lift_limit_from_tail_length