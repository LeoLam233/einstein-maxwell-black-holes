import GEODESIC_ACTUAL_CHART_CONE_R2
import TOD4_TOD5_S1_ACTUAL_TRUE_UNIFORM_FUTURE_COVECTOR_MARGIN_PAYS_STRICT_SPACELIKENESS_OF_THE_ACTUAL_SMOOTH_GRAPH_R3

open Set Filter Function Topology Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 2900000 in
/-- A weakly nonnegative future height conormal cannot have
a timelike tangent. Orient a hypothetical timelike kernel
vector in the true metric, then subtract a small amount of
the normalized time coordinate. It stays in the open true
future cone but has strictly negative conormal evaluation. -/
theorem actualS1_the_true_future_weak_height_conormal_controls_its_own_physical_graph_kernel
    (g : Cov2) (O : Set SpaceTimeModel) (V : SpaceTimeModel→SpaceTimeModel)
    (C : ChartCone g O V) (x : SpaceTimeModel) (X : x∈O)
    (J : (ℝ×E)→L[ℝ]SpaceTimeModel) (s : E→L[ℝ]ℝ)
    (weak : ∀ z : ℝ×E,ChartCausal g V x (J z)→0≤z.1-s z.2) :
    ∀ a : E,0≤chartB g x (J (s a,a)) (J (s a,a)) := by
  intro a
  let G := chartB g x
  let L : (ℝ×E)→L[ℝ]ℝ := ContinuousLinearMap.fst ℝ ℝ E-
    s.comp (ContinuousLinearMap.snd ℝ ℝ E)
  let w : ℝ×E := (s a,a)
  let v : ℝ×E := (1,0)
  have lv : L v=1 := by simp [L,v]
  have lw : L w=0 := sub_self _
  have weak' (u : ℝ×E) (U : ChartCausal g V x (J u)) : 0≤L u := weak u U
  by_contra T
  have Tt : G (J w) (J w)<0 := lt_of_not_ge T
  have Jw : J w≠0 := by
    intro h
    simp only [h,map_zero] at Tt
    exact (lt_irrefl _ Tt).elim
  have ne : G (J w) (V x)≠0 := by
    intro Z
    exact (not_le_of_gt (C.time x X)) (C.perp x X (J w) (V x) Jw Tt.le Z)
  have signed : ∃ z : ℝ×E,L z=0∧ChartTimelike g V x (J z) := by
    rcases lt_or_gt_of_ne ne with H|H
    · exact ⟨w,lw,Tt,H⟩
    · refine ⟨-w,by rw [map_neg,lw,neg_zero],?_,?_⟩
      · simp only [map_neg,_root_.neg_apply,neg_neg]
        exact Tt
      · simp only [map_neg,_root_.neg_apply,neg_lt_zero]
        exact H
  obtain ⟨z,lz,zt,zV⟩ := signed
  let line : ℝ→SpaceTimeModel := fun t=>J (z+t • v)
  have c : Continuous line := J.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have qC : Continuous (fun t=>G (line t) (line t)) := (G.continuous.comp c).clm_apply c
  have fC : Continuous (fun t=>G (line t) (V x)) :=
    (G.continuous.comp c).clm_apply continuous_const
  have l0 : line 0=J z := by simp only [line,zero_smul,add_zero]
  have q₀ : G (line 0) (line 0)<0 := l0.symm ▸ zt
  have f₀ : G (line 0) (V x)<0 := l0.symm ▸ zV
  have near : ∀ᶠ t : ℝ in 𝓝 0,G (line t) (line t)<0∧G (line t) (V x)<0 :=
    (qC.continuousAt.eventually_lt continuousAt_const q₀).and
      (fC.continuousAt.eventually_lt continuousAt_const f₀)
  obtain ⟨δ,δ₀,D⟩ := Metric.mem_nhds_iff.mp near
  let t := -δ/2
  have tn : t<0 := by dsimp [t]; linarith only [δ₀]
  have tb : t∈ball (0:ℝ) δ := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_neg tn]
    dsimp [t]
    linarith only [δ₀]
  have W := D tb
  have H := weak' (z+t • v) ⟨W.1.le,W.2⟩
  rw [map_add,map_smul,lz,lv,smul_eq_mul,mul_one,zero_add] at H
  exact (not_lt_of_ge H) tn

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_true_future_weak_height_conormal_controls_its_own_physical_graph_kernel
