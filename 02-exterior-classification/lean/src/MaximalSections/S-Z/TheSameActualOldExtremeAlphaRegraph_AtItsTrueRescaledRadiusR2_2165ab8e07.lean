import C30RTod5TheSameUncutOriginalOldMaximalLimitKeepsTheExactInnerPowerHeightAndItsTrueExtremeScaledSmallness

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The true fixed-alpha extreme regraph carries precisely the old
section's vanishing scaled height. At a given positive radius, its
rapid stationary angle and slow material drift are the two actual
changes of label of that same graph. This pays the small whole height
and the exact orbit/time identities, prior to any derivative bound. -/
theorem c30rTod5_the_actual_fixed_alpha_regraph_of_the_same_old_extreme_section_keeps_its_true_label_clock_and_uniformly_small_scaled_height
    {Q C:Type*}[TopologicalSpace Q][TopologicalSpace C]
    (e:OpenPartialHomeomorph Q (ℝ×C))(P:ℝ→C→C)(Φ:C×ℝ→C)
    (b l s₀ B σ:ℝ)(ss:σ^2=1)(u:Q→ℝ)(h:ℝ×C→ℝ)
    (tar:e.target=Ioi b×ˢ(univ:Set C))
    (height:∀q∈e.source,s₀≤(e q).1→
      |u q|≤B+17*(Real.exp (-(e q).1))^(-(1/2:ℝ)))
    (read:∀d>l,∀α:C,h (d,α)=σ*u (e.symm (d,P (-h (d,α)) (Φ (α,-(Real.exp (-d)*h (d,α))))))) :
    ∀δ>0,∃ε₀>0,∀ε∈Ioo (0:ℝ) ε₀,∀x∈Icc (1/4:ℝ) 4,∀α:C,
      let d:= -Real.log (ε*x)
      let v:=ε*h (d,α)
      let y:=P (-(v/ε)) (Φ (α,-(x*v)))
      let q:=e.symm (d,y)
      l<d ∧ q∈e.source ∧ e q=(d,y) ∧ ε*u q=σ*v ∧ |v|≤δ/2:=by
  intro δ δp
  obtain ⟨η,ηp,small⟩:=
    c30rTod5_the_same_global_old_extreme_limit_has_uniformly_small_native_height_at_every_physical_ratio_on_its_whole_original_angular_body
      e b s₀ B tar u height δ δp
  let ε₀:=min η (Real.exp (-l)/4)
  have ep:0<ε₀:=lt_min ηp (by positivity)
  refine ⟨ε₀,ep,?_⟩
  intro ε E x R α d v y q
  have rp:0<ε*x:=mul_pos E.1 ((by norm_num:0<(1/4:ℝ)).trans_le R.1)
  have rlt:ε*x<Real.exp (-l):=by
    have H:ε<Real.exp (-l)/4:=E.2.trans_le (min_le_right _ _)
    have X:ε*x≤ε*4:=mul_le_mul_of_nonneg_left R.2 E.1.le
    linarith only [H,X]
  have deep:l<d:=by
    have j:=Real.log_lt_log rp rlt
    rw [Real.log_exp] at j
    change l< -Real.log (ε*x)
    linarith only [j]
  have t:v/ε=h (d,α):=by
    change (ε*h (d,α))/ε=h (d,α)
    field_simp [E.1.ne']
  have re:Real.exp (-d)=ε*x:=by
    change Real.exp (-(-Real.log (ε*x)))=ε*x
    rw [neg_neg,Real.exp_log rp]
  have drift:x*v=Real.exp (-d)*h (d,α):=by
    rw [re]
    dsimp only [v]
    ring
  have same:h (d,α)=σ*u q:=by
    have eq:=read d deep α
    change h (d,α)=σ*u (e.symm (d,P (-(v/ε)) (Φ (α,-(x*v)))))
    simpa only [t,drift] using eq
  have paid:=small ε ⟨E.1,E.2.trans_le (min_le_left _ _)⟩ x R y
  have qs:q∈e.source:=paid.1
  have loc:e q∈e.target:=e.map_source qs
  rw [tar] at loc
  have depth:(e q).1=d:=paid.2.1
  have atb:b<d:=by
    have above:b<(e q).1:=loc.1
    simpa only [depth] using above
  have ent:(d,y)∈e.target:=by
    rw [tar]
    exact ⟨atb,mem_univ y⟩
  have inv:e q=(d,y):=e.right_inv ent
  have time:ε*u q=σ*v:=by
    change ε*u q=σ*(ε*h (d,α))
    rw [same]
    linear_combination (-ε*u q)*ss
  have absσ:|σ|=1:=by
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,ss,one_pow])
  have bound:|v|≤δ/2:=by
    change |ε*h (d,α)|≤δ/2
    rw [same,show ε*(σ*u q)=σ*(ε*u q) by ring,abs_mul,absσ,one_mul]
    exact paid.2.2
  exact ⟨deep,qs,inv,time,bound⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_fixed_alpha_regraph_of_the_same_old_extreme_section_keeps_its_true_label_clock_and_uniformly_small_scaled_height
