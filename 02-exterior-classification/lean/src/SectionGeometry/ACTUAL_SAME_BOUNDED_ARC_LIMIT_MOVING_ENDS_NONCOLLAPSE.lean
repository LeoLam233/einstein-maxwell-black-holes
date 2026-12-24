import TOD4_S1_ACTUAL_BOUNDED_CAUSAL_ARC_UNIFORM_SUBSEQUENCE

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- A true finite arc endpoint at its own varying length passes
to the same limiting arc at its limiting length. In particular
disjoint compact end bands forbid a collapsed limiting duration. -/
theorem actualS1_same_bounded_native_arc_limit_keeps_both_moving_endpoints
    {Y : Type*} [MetricSpace Y] (U V : Set Y) (Uc : IsClosed U) (Vc : IsClosed V)
    (UV : Disjoint U V) (R : ℝ) (R0 : 0≤R)
    (γ : ℕ→ℝ→Y) (b : ℝ→Y) (L : NNReal)
    (d : ℕ→ℝ) (l : ℝ) (lt : Tendsto d atTop (𝓝 l))
    (dI : ∀ n,d n∈Icc (0:ℝ) R)
    (Lip : ∀ n,LipschitzOnWith L (γ n) (Icc 0 R))
    (data : ∀ᶠ n in atTop,γ n 0∈U ∧ γ n (d n)∈V)
    (limit : ∀ ε>0,∀ᶠ n in atTop,∀ t∈Icc (0:ℝ) R,dist (γ n t) (b t)<ε) :
    l∈Icc (0:ℝ) R ∧ 0<l ∧ b 0∈U ∧ b l∈V := by
  have lI : l∈Icc (0:ℝ) R := isClosed_Icc.mem_of_tendsto lt (Eventually.of_forall dI)
  have t0 : (0:ℝ)∈Icc (0:ℝ) R := ⟨le_rfl,R0⟩
  have p (t : ℝ) (T : t∈Icc (0:ℝ) R) : Tendsto (fun n=>γ n t) atTop (𝓝 (b t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε E
    exact (limit ε E).mono (fun n N=>N t T)
  have U₀ : b 0∈U := Uc.mem_of_tendsto (p 0 t0) (data.mono fun _ D=>D.1)
  have J : Tendsto (fun n=>(L:ℝ)*dist (d n) l) atTop (𝓝 0) := by
    have H : Tendsto (fun n=>dist (d n) l) atTop (𝓝 (dist l l)) := lt.dist tendsto_const_nhds
    simpa only [dist_self,mul_zero] using H.const_mul (L:ℝ)
  have Q : Tendsto (fun n=>γ n (d n)) atTop (𝓝 (b l)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε E
    filter_upwards [J.eventually (Iio_mem_nhds (half_pos E)),limit (ε/2) (half_pos E)] with n A B
    have C := (Lip n).dist_le_mul (d n) (dI n) l lI
    have T := dist_triangle (γ n (d n)) (γ n l) (b l)
    linarith only [A,B l lI,C,T]
  have V₀ : b l∈V := Vc.mem_of_tendsto Q (data.mono fun _ D=>D.2)
  have L0 : 0<l := by
    by_contra! H
    have D : l=0 := le_antisymm H lI.1
    rw [D] at V₀
    exact Set.disjoint_left.mp UV U₀ V₀
  exact ⟨lI,L0,U₀,V₀⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_bounded_native_arc_limit_keeps_both_moving_endpoints
