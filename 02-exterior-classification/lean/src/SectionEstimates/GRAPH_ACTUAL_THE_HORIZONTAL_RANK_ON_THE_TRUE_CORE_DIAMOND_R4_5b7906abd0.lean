import TOD4_TOD5_GRAPH_ACTUAL_THE_ORIGINAL_COMPACT_CORE_HAS_ONE_TRUE_FIXED_END_TIMELIKE_PATH_DIAMOND_FOR_ALL_LATER_GRAPH_METRICS_R3
import DOC_ACTUAL_NULL_ENERGY_CORE_R2
import TOD4_HORIZONTAL_SHARP_ACTUAL_CONGRUENCE_R3

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Manifold Topology ContDiff BigOperators
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

set_option maxHeartbeats 4400000 in
/-- A real old future timelike vector remains future when
the new Lorentz cone contains the whole old timelike cone.
Use the same old timelike observer to choose its time
component. Neither an extra stationary timelike observer
nor bounded time along the candidate path is assumed. -/
theorem actualGraph_true_timelike_cone_widening_keeps_the_old_future_orientation
    (g g' : MetricField M) (l : LorentzSignature g) (L' : LorentzSignature g')
    (p : M) (V : (x : M)→TVec x) (u : TVec p)
    (T : g p (V p) (V p)<0)
    (expand : ∀ v : TVec p,g p v v<0→g' p v v<0)
    (U : FutureTimelike g V p u) :
    FutureTimelike g' V p u := by
  let T₀ := V p
  have Tt : g' p T₀ T₀<0 := expand T₀ T
  have Tn : T₀≠0 := by
    intro Q
    have Z : g' p (0 : TVec p) 0<0 := Q ▸ Tt
    simp at Z
  have sym (a b : TVec p) : g p a b=g p b a := by
    obtain ⟨A,H⟩ := l p
    rw [H,H,mul_comm (A a 0)]
    congr 1
    exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
  have sym' (a b : TVec p) : g' p a b=g' p b a := by
    obtain ⟨A,H⟩ := L' p
    rw [H,H,mul_comm (A a 0)]
    congr 1
    exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
  refine ⟨expand u U.1,?_⟩
  change g' p u T₀<0
  by_contra! N
  let a := -g' p T₀ T₀
  let b := g' p u T₀
  let w := a•u+b•T₀
  have a₀ : 0<a := neg_pos.mpr Tt
  have b₀ : 0≤b := N
  have ortho : g' p T₀ w=0 := by
    rw [sym' T₀ w]
    change g' p (a•u+b•T₀) T₀=0
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    dsimp only [a,b]
    ring
  have ga : g p u w<0 := by
    have h : g p u T₀<0 := U.2
    change g p u (a•u+b•T₀)<0
    simp only [map_add,map_smul,smul_eq_mul]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg a₀ U.1) (mul_nonpos_of_nonneg_of_nonpos b₀ h.le)
  have gb : g p T₀ w≤0 := by
    have h : g p T₀ u<0 := (sym T₀ u).trans_lt U.2
    change g p T₀ (a•u+b•T₀)≤0
    simp only [map_add,map_smul,smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos a₀.le h.le) (mul_nonpos_of_nonneg_of_nonpos b₀ T.le)
  have gw : g p w w<0 := by
    change g p (a•u+b•T₀) w<0
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg a₀ ga) (mul_nonpos_of_nonneg_of_nonpos b₀ gb)
  exact (not_le_of_gt (expand w gw)) (actualLorentz_causalPerp_nonnegative g' L' p T₀ w Tn Tt.le ortho)

set_option maxHeartbeats 4000000 in
/-- The original timelike paths in the compact true orbit
tube witness communication for each compared graph metric.
The only additional data are the positive scalar and the
nonnegative rank decrement on that very tube. -/
theorem actualGraph_true_horizontal_rank_decrement_reuses_the_same_physical_timelike_paths
    (g g' : MetricField M) (L₀ : LorentzSignature g) (L₁ : LorentzSignature g')
    (V T : (x : M)→TVec x) (L : Set M)
    (a c : M→ℝ)
    (pos : ∀ x∈L,0<a x) (nonneg : ∀ x∈L,0≤c x)
    (vg : ∀ x∈L,g x (V x) (V x)<0)
    (form : ∀ x∈L,∀ u : TVec x,
      g' x u u=a x*(g x u u-c x*(g x u (T x))^2))
    {p q : M} (path : actualGraphTrueTimelikeConnectsOn g V L p q) :
    actualGraphTrueTimelikeConnectsOn g' V L p q := by
  apply actualGraph_same_true_paths_are_timelike_for_any_other_metric_preserving_the_future_cone_on_their_actual_carrier
    g g' V V L _ path
  intro x X u U
  apply actualGraph_true_timelike_cone_widening_keeps_the_old_future_orientation
    g g' L₀ L₁ x V u (vg x X) _ U
  intro v vT
  rw [form x X v]
  exact mul_neg_of_pos_of_neg (pos x X)
    (sub_neg_of_lt (vT.trans_le (mul_nonneg (nonneg x X) (sq_nonneg _))))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_true_timelike_cone_widening_keeps_the_old_future_orientation
#print axioms EMClassification.Tod4.actualGraph_true_horizontal_rank_decrement_reuses_the_same_physical_timelike_paths
