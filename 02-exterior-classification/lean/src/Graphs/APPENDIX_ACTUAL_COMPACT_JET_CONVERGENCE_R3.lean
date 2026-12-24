import TOD4_GRAPH_APPENDIX_ACTUAL_SMOOTH_JET_CHAIN_R3
import TOD4_GRAPH_APPENDIX_ACTUAL_UNIFORMON_MULTIPLIER
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Uniform convergence of the entire physical 1-jet, and of a
coefficient applied to it on the same compact jet range.
These are the exact F_x, F_u, and F_p multipliers. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphJetWithSlopes (u : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ) (x : SpaceModel) : ActualGraphFullJet :=
  (x,u x,WithLp.toLp 2 (fun i=>v i x))

theorem actualGraphJet_original_slope_slots (u : SpaceModel→ℝ) :
    actualGraphJetWithSlopes u (fun i x=>fderiv ℝ u x (endUnitAxis i))=actualGraphFullJetDisplay u := by
  funext x
  unfold actualGraphJetWithSlopes actualGraphFullJetDisplay horizonWrittenDualVector
  have E : (fun i : Ix3=>fderiv ℝ u x (endUnitAxis i))=
      (fun i : Ix3=>fderiv ℝ u x ((EuclideanSpace.basisFun Ix3 ℝ) i)) := by
    funext i
    rw [endUnitAxis_basis]
  rw [E]

theorem actualGraph_written_three_slope_norm_bound (a b : Ix3→ℝ) :
    ‖WithLp.toLp 2 a-WithLp.toLp 2 b‖≤|a 0-b 0|+|a 1-b 1|+|a 2-b 2| := by
  let v : SpaceModel := (WithLp.toLp 2 a-WithLp.toLp 2 b)
  have E : v=∑ i : Ix3,(a i-b i) • endUnitAxis i :=
    (sum_smul_endUnitAxis v).symm
  change ‖v‖≤_
  rw [E]
  refine (norm_sum_le _ _).trans_eq ?_
  have h (i : Ix3) : ‖endUnitAxis i‖=1 := by
    rw [endUnitAxis_basis]
    exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one i
  simp only [norm_smul,Real.norm_eq_abs,h,mul_one,Fin.sum_univ_three,add_assoc]

theorem actualGraph_same_jet_uniformOn
    (u : ℕ→SpaceModel→ℝ) (v : ℕ→Ix3→SpaceModel→ℝ)
    (U : SpaceModel→ℝ) (V : Ix3→SpaceModel→ℝ) (S : Set SpaceModel)
    (h : TendstoUniformlyOn u U atTop S)
    (k : ∀ i,TendstoUniformlyOn (fun n=>v n i) (V i) atTop S) :
    TendstoUniformlyOn (fun n=>actualGraphJetWithSlopes (u n) (v n))
      (actualGraphJetWithSlopes U V) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro δ hδ
  have d : 0<δ/4 := by positivity
  have K (i : Ix3) := (Metric.tendstoUniformlyOn_iff.mp (k i)) (δ/4) d
  filter_upwards [h (δ/4) d,K 0,K 1,K 2] with n hn h0 h1 h2 x hx
  have E (i : Ix3) (gt : dist (V i x) (v n i x)<δ/4) : |V i x-v n i x|<δ/4 := by
    simpa only [Real.dist_eq] using gt
  have Q := actualGraph_written_three_slope_norm_bound (fun i=>V i x) (fun i=>v n i x)
  change dist (x,U x,WithLp.toLp 2 (fun i=>V i x)) (x,u n x,WithLp.toLp 2 (fun i=>v n i x))<δ
  rw [Prod.dist_eq,dist_self,Prod.dist_eq,dist_eq_norm,max_lt_iff,max_lt_iff]
  exact ⟨hδ,(hn x hx).trans (by linarith only [hδ]),Q.trans_lt (by linarith only [E 0 (h0 x hx),E 1 (h1 x hx),E 2 (h2 x hx),hδ])⟩

theorem actualGraph_same_jet_coefficient_uniformOn
    {X Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (J : ℕ→X→Y) (j : X→Y) (f : Y→Z) (S : Set X) (K : Set Y)
    (kc : IsCompact K) (fc : ContinuousOn f K)
    (h : TendstoUniformlyOn J j atTop S) (jK : ∀ x∈S,j x∈K)
    (JK : ∀ᶠ n in atTop,∀ x∈S,J n x∈K) :
    TendstoUniformlyOn (fun n=>f∘J n) (f∘j) atTop S := by
  have W : UniformContinuousOn f K := kc.uniformContinuousOn_of_continuous fc
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  obtain ⟨δ,hδ,E⟩ := Metric.uniformContinuousOn_iff.mp W ε hε
  filter_upwards [h δ hδ,JK] with n hn kn x hx
  exact E (j x) (jK x hx) (J n x) (kn x hx) (hn x hx)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphJet_original_slope_slots
#print axioms EMClassification.Tod4.actualGraph_written_three_slope_norm_bound
#print axioms EMClassification.Tod4.actualGraph_same_jet_uniformOn
#print axioms EMClassification.Tod4.actualGraph_same_jet_coefficient_uniformOn
