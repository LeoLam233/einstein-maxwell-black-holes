import integration_tod3.RecoveryActualRoundExteriorDevelopment
import integration_tod3.RecoveryActualPuncturedHomeomorphism

namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000

theorem kn_actual_the_positive_original_scalar_branch_bounds_the_excess_of_each_developing_radius_above_its_true_inner_radius_by_twice_the_unscaled_lapse
    (μ p N d:ℝ) (mp:0<μ) (pp:0<p) (np:0<N) (dn:0≤d) (sq:p^2-N^2=d^2):
    μ*d<μ*(p+N) ∧ μ*(p+N)≤μ*d+2*μ*N:=by
  have dp:d≤p:=(sq_le_sq₀ dn pp.le).mp (by linarith only [sq,sq_nonneg N])
  have pd:p≤d+N:=by
    have aux:0≤d*N:=mul_nonneg dn np.le
    apply (sq_le_sq₀ pp.le (add_nonneg dn np.le)).mp
    nlinarith only [sq,aux]
  constructor
  · exact mul_lt_mul_of_pos_left (dp.trans_lt (lt_add_of_pos_right p np)) mp
  · have t:=mul_le_mul_of_nonneg_left pd mp.le
    linarith only [t]

theorem kn_actual_the_original_finite_inner_lapse_decay_and_outer_escape_pay_every_compact_developing_strip_with_no_postulated_properness_or_inner_angular_limit
    {B I:Type*} [TopologicalSpace B] [Fintype I] (Y:B→SpaceModel) (Yc:Continuous Y)
    (c:SpaceModel) (μ d:ℝ) (mp:0<μ) (dn:0≤d) (p N:B→ℝ)
    (pp:∀x,0<p x) (np:∀x,0<N x) (sq:∀x,p x^2-N x^2=d^2)
    (distY:∀x,dist (Y x) c=μ*(p x+N x))
    (T:I→ℕ→Set B) (O:ℕ→Set B) (td:∀i,Antitone (T i)) (od:Antitone O)
    (core:∀n,IsCompact ((⋃i,T i n)∪O n)ᶜ)
    (endN:∀i (ε:ℝ),0<ε→∃n,∀x∈T i n,N x<ε)
    (endOut:∀b:ℝ,∃n,∀x∈O n,b<dist (Y x) c):
    (∀x,μ*d<dist (Y x) c) ∧
      (∀a b:ℝ,μ*d<a→IsCompact {x:B|dist (Y x) c∈Icc a b}) ∧
      ∃K:ℝ,∀x, K<‖Y x‖→x∈O 0:=by
  classical
  have bounds (x:B):μ*d<dist (Y x) c ∧ dist (Y x) c≤μ*d+2*μ*N x:=by
    rw [distY]
    exact kn_actual_the_positive_original_scalar_branch_bounds_the_excess_of_each_developing_radius_above_its_true_inner_radius_by_twice_the_unscaled_lapse μ (p x) (N x) d mp (pp x) (np x) dn (sq x)
  have allInner (a:ℝ) (ha:μ*d<a):∃n:ℕ,∀i x,x∈T i n→dist (Y x) c<a:=by
    let ε:=(a-μ*d)/(2*μ)
    have q:0<ε:=div_pos (sub_pos.mpr ha) (mul_pos (by norm_num) mp)
    choose n bound using fun i=>endN i ε q
    let n₀:=Finset.univ.sup n
    refine ⟨n₀,?_⟩
    intro i x hx
    have le:n i≤n₀:=Finset.le_sup (f:=n) (Finset.mem_univ i)
    have h:=bound i x (td i le hx)
    have w:N x*(2*μ)<a-μ*d:=(lt_div_iff₀ (mul_pos (by norm_num : 0<(2:ℝ)) mp)).mp h
    linarith only [(bounds x).2,w]
  refine ⟨fun x=>(bounds x).1,?_,?_⟩
  · intro a b ha
    obtain ⟨m,H⟩:=allInner a ha
    obtain ⟨k,G⟩:=endOut b
    refine (core (max m k)).of_isClosed_subset (isClosed_Icc.preimage (Yc.dist continuous_const)) ?_
    intro x hx
    change a≤dist (Y x) c ∧ dist (Y x) c≤b at hx
    rintro (inn|out)
    · obtain ⟨i,hi⟩:=mem_iUnion.mp inn
      exact (H i x (td i (le_max_left m k) hi)).not_ge hx.1
    · exact (G x (od (le_max_right m k) out)).not_ge hx.2
  · obtain ⟨m,H⟩:=allInner (μ*d+1) (by linarith)
    obtain ⟨j,hj⟩:=((core m).image Yc).isBounded.exists_norm_le
    refine ⟨max j (μ*d+1+‖c‖),?_⟩
    intro x hx
    by_contra h
    have o:x∉O m:=fun p=>h (od (Nat.zero_le m) p)
    by_cases t:x∈⋃i,T i m
    · obtain ⟨i,ii⟩:=mem_iUnion.mp t
      have g:=H i x ii
      have tt:=dist_triangle (Y x) c 0
      rw [dist_zero_right,dist_zero_right] at tt
      linarith only [tt,g,(le_max_right j (μ*d+1+‖c‖)).trans_lt hx]
    · have e:x∈((⋃i,T i m)∪O m)ᶜ:=fun h=>h.elim t o
      exact ((le_max_left j _).trans_lt hx).not_ge (hj _ ⟨x,e,rfl⟩)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_finite_inner_lapse_decay_and_outer_escape_pay_every_compact_developing_strip_with_no_postulated_properness_or_inner_angular_limit
