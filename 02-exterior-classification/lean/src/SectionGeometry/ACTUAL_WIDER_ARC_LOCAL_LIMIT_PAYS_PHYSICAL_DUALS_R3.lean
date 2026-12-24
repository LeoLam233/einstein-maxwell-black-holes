import TOD4_S1_ACTUAL_WIDER_CURVE_SAME_CONORMAL_INCREMENTS_R3
import TOD4_S1_ACTUAL_TEMPORAL_LOCAL_CLOCK_CAUSAL_LIMIT_R3

open Set Filter Function Metric MeasureTheory
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- One locally uniform limit of the actually widened arcs
retains the original physical clock chord through the same
center. No convergence of arc derivatives is assumed. -/
theorem actualS1_shrinking_wider_curves_pay_limit_local_clock_chord
    (G : Cov2) (V : SpaceTimeModel→SpaceTimeModel)
    (O : Set SpaceTimeModel) (Oo : IsOpen O)
    (C : ChartCone G O V) (GC : ContinuousOn (chartB G) O)
    (γ : ℕ→ℝ→SpaceTimeModel) (b : ℝ→SpaceTimeModel) (a d t c : ℝ)
    (tI : t∈Ioo a d) (c0 : 0<c) (bO : b t∈O) (bc : ContinuousAt b t)
    (ell : SpaceTimeModel→L[ℝ]ℝ)
    (strict : ∀ u,ChartCausal G V (b t) u→0<ell u)
    (relax : ℕ→ℝ) (relax0 : Tendsto relax atTop (𝓝 0))
    (uniform : ∀ r>0,∀ᶠ n in atTop,∀ s∈Ioo a d,dist (γ n s) (b s)<r)
    (point : ∀ s∈Ioo a d,Tendsto (fun n=>γ n s) atTop (𝓝 (b s)))
    (Lip : ∀ n,∃ K : NNReal,LipschitzOnWith K (γ n) (Ioo a d))
    (vel : ∀ n,∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo a d→
      DifferentiableAt ℝ (γ n) s ∧ c≤‖deriv (γ n) s‖ ∧
      chartB G (γ n s) (deriv (γ n) s) (deriv (γ n) s)≤relax n*‖deriv (γ n) s‖^2 ∧
      chartB G (γ n s) (deriv (γ n) s) (V (γ n s))≤0) :
    ∃ m>0,∀ᶠ s in 𝓝[>] t,m*(s-t)≤ell (b s-b t) := by
  obtain ⟨ε,ε0,E⟩ := actualS1_original_strict_conormal_uniform_on_wider_unit_cones
    G V O Oo (b t) bO C GC (fun _=>ell) continuousOn_const strict
  have half : 0<ε/2 := half_pos ε0
  have Nb : ∀ᶠ s in 𝓝 t,s∈Ioo a d ∧ b s∈ball (b t) (ε/2) :=
    (show ∀ᶠ s in 𝓝 t,s∈Ioo a d from Ioo_mem_nhds tI.1 tI.2).and
      (bc.tendsto.eventually (ball_mem_nhds _ half))
  obtain ⟨r,r0,R⟩ := Metric.nhds_basis_ball.mem_iff.mp Nb
  let I := Ioo (t-r) (t+r)
  have J (s : ℝ) (S : s∈I) : s∈Ioo a d ∧ b s∈ball (b t) (ε/2) := by
    apply R
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith only [S.1],by linarith only [S.2]⟩
  have It : t∈I := ⟨sub_lt_self _ r0,lt_add_of_pos_right _ r0⟩
  have Ni : ∀ᶠ s in 𝓝 t,s∈I := Ioo_mem_nhds It.1 It.2
  have Neigh : ∀ᶠ s in 𝓝[>] t,s∈I := Ni.filter_mono nhdsWithin_le_nhds
  have εBound : ∀ᶠ n in atTop,relax n≤ε := (relax0.eventually (Iio_mem_nhds ε0)).mono (fun _ L=>L.le)
  refine ⟨ε*c,mul_pos ε0 c0,?_⟩
  filter_upwards [Neigh,(self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] t,t<s)] with s SI ts
  have M : ∀ᶠ n in atTop,ε*c*(s-t)≤ell (γ n s-γ n t) := by
    filter_upwards [uniform (ε/2) half,εBound] with n un small
    obtain ⟨K,KN⟩ := Lip n
    have l := KN.mono (show I⊆Ioo a d from fun q Q=>(J q Q).1)
    have Z : ∀ᵐ q ∂(volume : Measure ℝ),q∈I→
        DifferentiableAt ℝ (γ n) q ∧ c≤‖deriv (γ n) q‖ ∧
        chartB G (γ n q) (deriv (γ n) q) (deriv (γ n) q)≤ε*‖deriv (γ n) q‖^2 ∧
        chartB G (γ n q) (deriv (γ n) q) (V (γ n q))≤0 := by
      filter_upwards [vel n] with q Q T
      obtain ⟨D,S,P,F⟩ := Q (J q T).1
      exact ⟨D,S,P.trans (mul_le_mul_of_nonneg_right small (sq_nonneg _)),F⟩
    have B (q : ℝ) (Q : q∈I) : γ n q∈ball (b t) ε := by
      rw [mem_ball]
      have h := (dist_triangle (γ n q) (b q) (b t)).trans_lt
        (add_lt_add (un q (J q Q).1) (mem_ball.mp (J q Q).2))
      linarith only [h]
    exact actualS1_wider_Lipschitz_curve_same_load_clock_chord G V ell (γ n)
      (t-r) (t+r) ε c ε0 c0 l (fun q Q=> (E (γ n q) (B q Q)).2)
      Z t It s SI ts.le
  exact actualS1_actual_causal_limit_preserves_clock_chord γ b ell (ε*c) t s
    (point t tI) (point s (J s SI).1) M

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_shrinking_wider_curves_pay_limit_local_clock_chord