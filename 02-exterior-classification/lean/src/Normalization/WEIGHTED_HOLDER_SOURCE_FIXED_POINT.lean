import TOD2_NORM_WEIGHTED_HOLDER_GEOMETRIC_SOURCE_LIMIT

/-! The weighted Neumann step in the exact same all-space source
class. No linearity on nonintegrable arbitrary fields is assumed. -/
namespace EMClassification
open Set Filter Metric
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem norm_weighted_holder_source_fixed_point
    {X:Type*} (w:X→ℝ) (m:X→X→ℝ) (w0:∀x,0≤w x) (m0:∀x y,0≤m x y)
    (T:(X→ℝ)→(X→ℝ)) (D q:ℝ) (D0:0≤D) (q0:0≤q) (q1:q<1)
    (start:normWeightedHolderSource w m D (T 0))
    (preserve:∀f,(∃C≥0,normWeightedHolderSource w m C f)→
      ∃C≥0,normWeightedHolderSource w m C (T f))
    (contract:∀f g A B C,0≤C→normWeightedHolderSource w m A f→
      normWeightedHolderSource w m B g→normWeightedHolderSource w m C (f-g)→
      normWeightedHolderSource w m (q*C) (T f-T g)) :
    ∃f,T f=f ∧ normWeightedHolderSource w m (D/(1-q)) f := by
  let P : ℕ→X→ℝ := Nat.rec 0 (fun _ u=>T u)
  have hp (n:ℕ) : ∃C≥0,normWeightedHolderSource w m C (P n) := by
    induction n with
    | zero => exact ⟨0,le_rfl,by simp [P,normWeightedHolderSource]⟩
    | succ n ih =>
      change ∃C≥0,normWeightedHolderSource w m C (T (P n))
      exact preserve _ ih
  have step (n:ℕ) : normWeightedHolderSource w m (D*q^n) (P (n+1)-P n) := by
    induction n with
    | zero => simpa [P] using start
    | succ n ih =>
      obtain ⟨A,_,HA⟩ := hp (n+1)
      obtain ⟨B,_,HB⟩ := hp n
      have E := contract _ _ A B (D*q^n) (by positivity) HA HB ih
      change normWeightedHolderSource w m (D*q^(n+1)) (T (P (n+1))-T (P n))
      rwa [show D*q^(n+1)=q*(D*q^n) by rw [pow_succ];ring]
  obtain ⟨u,lim,err⟩ := norm_weighted_holder_source_geometric_limit w m w0 m0 P D q D0 q0 q1 step
  have U : normWeightedHolderSource w m (D/(1-q)) u := by simpa [P] using err 0
  refine ⟨u,?_,U⟩
  funext x
  have h0 : Tendsto (fun n=>q*(D*q^n/(1-q))*w x) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div,zero_mul] using
      ((((tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).const_mul D).div_const (1-q)).const_mul q).mul_const (w x)
  have e (n:ℕ) : |T u x-P (n+1) x|≤q*(D*q^n/(1-q))*w x := by
    obtain ⟨C,_,HC⟩ := hp n
    have L := contract u (P n) _ C _ (div_nonneg (by positivity) (by linarith only [q1])) U HC (err n)
    exact L.1 x
  have v : Tendsto (fun n=>P (n+1) x) atTop (𝓝 (u x)) :=
    (lim x).comp (tendsto_add_atTop_nat 1)
  have A : Tendsto (fun _ : ℕ=>T u x) atTop (𝓝 (T u x)) := tendsto_const_nhds
  have E := le_of_tendsto_of_tendsto (A.sub v).abs h0 (Eventually.of_forall e)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp E)

end
end EMClassification
#print axioms EMClassification.norm_weighted_holder_source_fixed_point
