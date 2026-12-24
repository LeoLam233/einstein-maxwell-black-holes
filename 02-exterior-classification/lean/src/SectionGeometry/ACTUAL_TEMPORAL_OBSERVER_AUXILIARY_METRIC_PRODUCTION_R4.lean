import TOD6_HORIZON_ACTUAL_AUXILIARY_OBSERVER_SMOOTH_R3
import TOD4_S1_ACTUAL_TEMPORAL_AUXILIARY_EXP_TRUE_JOINT_R2

open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
noncomputable section

def actualS1AuxiliaryObserverMetric (G : Cov2)
    (V : SpaceTimeModel→SpaceTimeModel) : Cov2 :=
  fun x i j=>horizon_auxiliary_observer_form (chartB G x) (V x) (eAxis i) (eAxis j)

theorem actualS1_auxiliary_observer_metric_has_same_physical_pairings
    (G : Cov2) (V : SpaceTimeModel→SpaceTimeModel) (x u v : SpaceTimeModel) :
    chartB (actualS1AuxiliaryObserverMetric G V) x u v=
      horizon_auxiliary_observer_form (chartB G x) (V x) u v := by
  let A := horizon_auxiliary_observer_form (chartB G x) (V x)
  rw [chartB_eval]
  change (∑ i : Ix4,∑ j : Ix4,A (eAxis i) (eAxis j) * (u i * v j))=A u v
  symm
  conv_lhs => rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

/-- A smooth actual future observer and the actual Lorentz tensor
supply a written positive auxiliary metric, in precisely the
same coordinates, ready for its own native Riemannian Exp. -/
theorem actualS1_temporal_observer_produces_original_auxiliary_metric
    {G : Cov2} {O : Set SpaceTimeModel} {V : SpaceTimeModel→SpaceTimeModel}
    (K : ChartCone G O V) (Oo : IsOpen O)
    (B : ContDiffOn ℝ ∞ (chartB G) O) (VS : ContDiffOn ℝ ∞ V O) :
    let H := actualS1AuxiliaryObserverMetric G V
    (∀ i j,ContDiffOn ℝ ∞ (fun x=>H x i j) O) ∧
    (∀ x∈O,∀ u≠(0:SpaceTimeModel),0<chartB H x u u) ∧
    ∀ x∈O,(H x).det≠0 := by
  intro H
  have Pos (x : SpaceTimeModel) (X : x∈O) (u : SpaceTimeModel) (U : u≠0) :
      0<chartB H x u u := by
    rw [actualS1_auxiliary_observer_metric_has_same_physical_pairings]
    exact horizon_auxiliary_observer_form_pos K X u U
  refine ⟨?_,Pos,?_⟩
  · intro i j x X
    have A := horizon_auxiliary_observer_form_smooth_at (chartB G) V x
      (B.contDiffAt (Oo.mem_nhds X)) (VS.contDiffAt (Oo.mem_nhds X)) (K.time x X).ne
    exact ((A.clm_apply contDiffAt_const).clm_apply contDiffAt_const).contDiffWithinAt
  · intro x X
    apply isUnit_iff_ne_zero.mp
    apply (Matrix.isUnit_iff_isUnit_det (H x)).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro a b EQ
    by_contra N
    let c : Ix4→ℝ := a-b
    have C0 : c≠0 := sub_ne_zero.mpr N
    let v : SpaceTimeModel := WithLp.toLp 2 c
    have V0 : v≠0 := by
      intro E
      exact C0 (congrArg WithLp.ofLp E)
    have U : (H x) *ᵥ c=0 := by rw [show c=a-b from rfl,Matrix.mulVec_sub,EQ,sub_self]
    have Q := Pos x X v V0
    rw [chartB_eval] at Q
    have RH (i : Ix4) : (∑ j : Ix4,H x i j*(v i*v j))=((H x) *ᵥ c) i*v i := by
      simp only [Matrix.mulVec, dotProduct,Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      change H x i j * (c i * c j)=H x i j*c j*c i
      ring
    simp only [RH,U,Pi.zero_apply,zero_mul,Finset.sum_const_zero] at Q
    exact (lt_irrefl 0 Q)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_auxiliary_observer_metric_has_same_physical_pairings
#print axioms EMClassification.Tod4.actualS1_temporal_observer_produces_original_auxiliary_metric
