import TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem a_single_uniform_local_real_time_action_on_an_actual_compact_component_extends_uniquely_to_all_real_times_by_native_common_subdivision_without_a_global_completeness_assumption
    {G:Type*} [Monoid G] (φ:ℝ→G) (δ:ℝ) (positive:0<δ) (zero:φ 0=1)
    (localLaw:∀s t:ℝ,|s|<δ→|t|<δ→|s+t|<δ→φ (s+t)=φ s*φ t):
    ∃P:ℝ→G,P 0=1 ∧ (∀s t,P (s+t)=P s*P t) ∧
      (∀t,|t|<δ→P t=φ t) ∧
      (∀t (n:ℕ),0<n→|t/(n:ℝ)|<δ→P t=(φ (t/(n:ℝ)))^n) ∧
      ∀Q:ℝ→G,Q 0=1→(∀s t,Q (s+t)=Q s*Q t)→(∀t,|t|<δ→Q t=φ t)→Q=P:=by
  classical
  have powers (f:ℝ→G)(fz:f 0=1)(law:∀s t:ℝ,|s|<δ→|t|<δ→|s+t|<δ→f (s+t)=f s*f t)
      (a:ℝ)(n:ℕ)(bound:|(n:ℝ)*a|<δ):f ((n:ℝ)*a)=(f a)^n:=by
    induction n with
    | zero => simpa only [Nat.cast_zero,zero_mul,pow_zero] using fz
    | succ n ih =>
      have nn:0≤(n:ℝ):=Nat.cast_nonneg _
      have sp:|(n:ℝ)*a+a|<δ:=by simpa only [Nat.cast_succ,add_mul,one_mul] using bound
      have sq:((n:ℝ)+1)*|a|<δ:=by simpa only [Nat.cast_succ,abs_mul,abs_of_nonneg (add_nonneg nn zero_le_one)] using bound
      have sn:|(n:ℝ)*a|<δ:=by rw [abs_mul,abs_of_nonneg nn];linarith only [sq,abs_nonneg a]
      have sa:|a|<δ:=by nlinarith only [sq,mul_nonneg nn (abs_nonneg a)]
      rw [Nat.cast_succ,add_mul,one_mul,law _ _ sn sa sp,ih sn,pow_succ]
  have existsN(t:ℝ):∃n:ℕ,0<n ∧ |t/(n:ℝ)|<δ:=by
    obtain ⟨n,hn⟩:=exists_nat_gt (|t|/δ)
    have nr:0<(n:ℝ):=(div_nonneg (abs_nonneg _) positive.le).trans_lt hn
    have np:0<n:=by exact_mod_cast nr
    refine ⟨n,np,?_⟩
    rw [abs_div,abs_of_pos nr,div_lt_iff₀ nr]
    simpa only [mul_comm] using (div_lt_iff₀ positive).mp hn
  choose count countPos countGate using existsN
  let P:=fun t=>(φ (t/(count t:ℝ)))^(count t)
  have anyN(t:ℝ)(n:ℕ)(np:0<n)(nb:|t/(n:ℝ)|<δ):P t=(φ (t/(n:ℝ)))^n:=by
    let m:=count t
    have mr:0<(m:ℝ):=by exact_mod_cast countPos t
    have nr:0<(n:ℝ):=by exact_mod_cast np
    let a:=t/((n:ℝ)*(m:ℝ))
    have ma:(m:ℝ)*a=t/(n:ℝ):=by dsimp only [a];field_simp [mr.ne',nr.ne']
    have na:(n:ℝ)*a=t/(m:ℝ):=by dsimp only [a];field_simp [mr.ne',nr.ne']
    have A:φ (t/(m:ℝ))=(φ a)^n:=na ▸ powers φ zero localLaw a n (na.symm ▸ countGate t)
    have B:φ (t/(n:ℝ))=(φ a)^m:=ma ▸ powers φ zero localLaw a m (ma.symm ▸ nb)
    change (φ (t/(m:ℝ)))^m=(φ (t/(n:ℝ)))^n
    rw [A,B,←pow_mul,←pow_mul,Nat.mul_comm n m]
  have near(t:ℝ)(gate:|t|<δ):P t=φ t:=by
    simpa only [Nat.cast_one,div_one,pow_one] using anyN t 1 (by decide) (by simpa only [Nat.cast_one,div_one] using gate)
  have add(s t:ℝ):P (s+t)=P s*P t:=by
    let n:=count (|s|+|t|)
    have np:0<n:=countPos _
    have nn:|(|s|+|t|)/(n:ℝ)|<δ:=countGate _
    have nr:0<(n:ℝ):=by exact_mod_cast np
    have big:(|s|+|t|)/(n:ℝ)<δ:=by simpa only [abs_div,abs_of_nonneg (add_nonneg (abs_nonneg s) (abs_nonneg t)),abs_of_pos nr] using nn
    have bound(z:ℝ)(hz:|z|≤|s|+|t|):|z/(n:ℝ)|<δ:=by
      rw [abs_div,abs_of_pos nr]
      exact (div_le_div_of_nonneg_right hz nr.le).trans_lt big
    have bs:=bound s (le_add_of_nonneg_right (abs_nonneg t))
    have bt:=bound t (le_add_of_nonneg_left (abs_nonneg s))
    have both:=bound (s+t) (abs_add_le s t)
    have ab:|s/(n:ℝ)+t/(n:ℝ)|<δ:=by simpa only [add_div] using both
    have ba:|t/(n:ℝ)+s/(n:ℝ)|<δ:=by rwa [add_comm]
    have cm:Commute (φ (s/(n:ℝ))) (φ (t/(n:ℝ))):=(localLaw _ _ bs bt ab).symm.trans ((congrArg φ (add_comm _ _)).trans (localLaw _ _ bt bs ba))
    rw [anyN (s+t) n np both,anyN s n np bs,anyN t n np bt,add_div,localLaw _ _ bs bt ab,cm.mul_pow]
  refine ⟨P,(near 0 (by simpa using positive)).trans zero,add,near,anyN,?_⟩
  intro Q q0 qa match'
  funext t
  let n:=count t
  have nr:0<(n:ℝ):=by exact_mod_cast countPos t
  let a:=t/(n:ℝ)
  have fin:(n:ℝ)*a=t:=by dsimp only [a];field_simp [nr.ne']
  have all(n':ℕ):Q ((n':ℝ)*a)=(Q a)^n':=by
    induction n' with
    | zero=>simpa only [Nat.cast_zero,zero_mul,pow_zero] using q0
    | succ n' ih=>rw [Nat.cast_succ,add_mul,one_mul,qa,ih,pow_succ]
  have out:=all n
  rw [fin,match' a (countGate t)] at out
  exact out
end
end EMClassification
#print axioms EMClassification.a_single_uniform_local_real_time_action_on_an_actual_compact_component_extends_uniquely_to_all_real_times_by_native_common_subdivision_without_a_global_completeness_assumption
