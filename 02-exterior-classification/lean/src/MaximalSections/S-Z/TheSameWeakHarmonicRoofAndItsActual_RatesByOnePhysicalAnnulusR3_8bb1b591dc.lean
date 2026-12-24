import C30RTod5TheSameActualAffineAnnularWordsReturnEveryPhysicalFrechetRateWithoutChangingTheHeightOrItsPoleR2
import C30RTod6OneFixedPhysicalCutoffTurnsTheTrueLocalUniformJetsAndSubcriticalHeightIntoAllInteriorDerivativeRatesOfTheVerySameGraph
import TOD4_GRAPH_ACTUAL_OUTER_SAME_RADIAL_MONOPOLE_SCALED_FINITE_WORDS_R3

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap TopologicalSpace
open Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic Tod3.RestNewton
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel

/-- The true normalized roof and its unscaled Newton residue are two
readings on the same affine annulus. A strictly stronger zeroth residue
allows exact exponent four thirds at every order, while the original
height has order one half without loss. -/
theorem c30rTod5_the_same_physical_harmonic_height_and_its_exact_Newton_pole_pay_both_true_all_order_cartesian_rates
    (v:V→ℝ)(μ S T A R B D:ℝ)(T1:1≤T)(A1:1≤A)(Rp:0<R)(R8:R≤1/8)(B0:0≤B)(D0:0≤D)
    (vS:ContDiffOn ℝ ∞ v (restActualExteriorOpen S))
    (h₀:∀x:V,S<‖x‖→|v x|≤B*‖x‖^(-(1/2):ℝ))
    (h₁:∀x:V,S<‖x‖→|v x-restActualPureMonopole μ x|≤D*‖x‖^(-(7/5):ℝ))
    (tame:∀K:Set V,IsCompact K→K⊆ball 0 R→∀n:ℕ,∃C≥0,∀x:V,T<‖x‖→∀y∈K,
      ‖iteratedFDeriv ℝ n (fun z=>(A*‖x‖^(-(1/2):ℝ))⁻¹*restScaledAnnularCentered v x (‖x‖/4) z) y‖≤C):
    let E:=fun y=>v y-restActualPureMonopole μ y
    (∀n:ℕ,∃T'≥1,∃C≥0,∀x:V,T'<‖x‖→‖iteratedFDeriv ℝ n v x‖≤C*‖x‖^(-(1/2:ℝ)-(n:ℝ))) ∧
    (∀n:ℕ,∃T'≥1,∃C≥0,∀x:V,T'<‖x‖→‖iteratedFDeriv ℝ n E x‖≤C*‖x‖^(-(4/3:ℝ)-(n:ℝ))):=by
  intro E
  let S':ℝ:=max 1 S
  let T':ℝ:=max T (2*S')
  have S'1:1≤S':=le_max_left _ _
  have t1:1≤T':=T1.trans (le_max_left _ _)
  have st:S≤T':=(le_max_right 1 S).trans ((by linarith only [S'1]:S'≤2*S').trans (le_max_right _ _))
  let O:=restActualExteriorOpen S'
  let U:=ball (0:V) R
  have R2:R≤2:=R8.trans (by norm_num)
  let I:={x:V//T'<‖x‖}
  let r:I→ℝ:=fun i=>‖i.val‖
  let ε:I→ℝ:=fun i=>A*(r i)^(-(1/2):ℝ)
  let δ:I→ℝ:=fun i=>(r i)⁻¹
  let P:I→V→V:=fun i=>actualGraphOuterDilation i.val (r i/4)
  let W:I→V→ℝ:=fun i y=>(ε i)⁻¹*restScaledAnnularCentered v i.val (r i/4) y
  let M:I→V→ℝ:=fun i y=>r i*restActualPureMonopole μ (P i y)
  let L:I→V→ℝ:=fun i y=>E (P i y)
  have r1(i:I):1≤r i:=t1.trans i.property.le
  have rp(i:I):0<r i:=zero_lt_one.trans_le (r1 i)
  have ep(i:I):0<ε i:=mul_pos (zero_lt_one.trans_le A1) (Real.rpow_pos_of_pos (rp i) _)
  have eA(i:I):ε i≤A:=by
    change A*(r i)^(-(1/2):ℝ)≤A
    rw [Real.rpow_neg (rp i).le]
    exact (mul_le_mul_of_nonneg_left
      (inv_le_one_of_one_le₀ (Real.one_le_rpow (r1 i) (by norm_num))) (zero_le_one.trans A1)).trans_eq (mul_one _)
  have ds(i:I):δ i∈Ioc (0:ℝ) 1:=⟨inv_pos.mpr (rp i),inv_le_one_of_one_le₀ (r1 i)⟩
  have tx(i:I):T<‖i.val‖:=(le_max_left _ _).trans_lt i.property
  have pS(i:I)(y:V)(hy:y∈U):P i y∈O:=by
    have h:= (rest_actual_outer_affine_annulus_comparability i.val y (rp i) (ball_subset_ball R2 hy)).1
    have big:2*S'<r i:=(le_max_right _ _).trans_lt i.property
    change S'<‖P i y‖
    change r i/2≤‖P i y‖ at h
    linarith only [h,big]
  have cp(i:I):ContDiff ℝ ∞ (P i):=contDiff_const.add (contDiff_id.const_smul _)
  have vs'(i:I):ContDiffOn ℝ ∞ (v∘P i) U:=
    vS.comp (cp i).contDiffOn (fun y hy=>(le_max_right 1 S).trans_lt (pS i y hy))
  have written(i:I)(y:V):v (P i y)=ε i*W i y+v i.val:=by
    change v (P i y)=ε i*((ε i)⁻¹*(v (P i y)-v i.val))+v i.val
    rw [←mul_assoc,mul_inv_cancel₀ (ep i).ne',one_mul]
    ring
  have Wc(i:I):ContDiffOn ℝ ∞ (W i) U:=
    contDiffOn_const.mul ((vs' i).sub contDiffOn_const)
  have poleS:ContDiffOn ℝ ∞ (restActualPureMonopole μ) (restActualExteriorOpen S'):=by
    intro x hx
    have hn:0<‖x‖:=zero_lt_one.trans (S'1.trans_lt hx)
    exact (rest_actual_pole_smooth_on_nonzero μ x (norm_pos_iff.mp hn)).contDiffWithinAt
  have Mc(i:I):ContDiffOn ℝ ∞ (M i) U:=contDiffOn_const.mul
    (poleS.comp (cp i).contDiffOn (fun y hy=>pS i y hy))
  have Lc(i:I):ContDiffOn ℝ ∞ (L i) U:=(vs' i).sub (poleS.comp (cp i).contDiffOn (fun y hy=>pS i y hy))
  have shared(i:I):L i=(fun y=>ε i*W i y+v i.val-δ i*M i y):=by
    funext y
    have h:δ i*M i y=restActualPureMonopole μ (P i y):=by
      change (r i)⁻¹*(r i*restActualPureMonopole μ (P i y))=_
      rw [←mul_assoc,inv_mul_cancel₀ (rp i).ne',one_mul]
    change v (P i y)-restActualPureMonopole μ (P i y)=_
    rw [h,←written i y]
  have center:(0:V)∈U:=mem_ball_self Rp
  have p0(i:I):P i 0=i.val:=by simp [P,actualGraphOuterDilation]
  have baseScaled(n:ℕ):∃C≥0,∀x:V,T'<‖x‖→
      ‖iteratedFDeriv ℝ n (fun y=>v (actualGraphOuterDilation x (‖x‖/4) y)) 0‖≤C*‖x‖^(-(1/2):ℝ):=by
    by_cases n0:n=0
    · subst n
      refine ⟨B,B0,fun x hx=>?_⟩
      rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
      simpa only [actualGraphOuterDilation,smul_zero,add_zero] using h₀ x (st.trans_lt hx)
    · obtain ⟨C,C0,w⟩:=tame ({0}:Set V) isCompact_singleton (singleton_subset_iff.mpr center) n
      refine ⟨(3:ℝ)^n*(A*C),by positivity,fun x hx=>?_⟩
      let i:I:=⟨x,hx⟩
      have centerWords(K:List Ix3)(len:K.length=n):
          |restTrueCartesianIterated K (v∘P i) 0|≤(A*C)*(r i)^(-(1/2):ℝ):=by
        have ne:K≠[]:=fun eq=>n0 (by simpa [eq] using len.symm)
        have qs:(v∘P i)=(fun y=>ε i*W i y+v i.val-(0:ℝ)*W i y):=by
          funext y
          change v (P i y)=ε i*W i y+v i.val-(0:ℝ)*W i y
          simpa only [zero_mul,sub_zero] using written i y
        have same:=c30rTod5_the_true_cartesian_derivatives_of_a_scaled_difference_keep_only_the_original_two_graph_jets
          U isOpen_ball (W i) (W i) (Wc i) (Wc i) (ε i) 0 (v i.val) K center
        rw [actualOuter_rest_original_cartesian_words_are_same_words,qs,same,if_neg ne]
        simp only [add_zero,zero_mul,sub_zero,abs_mul,abs_of_pos (ep i)]
        have k:=c30rTod5_each_actual_cartesian_axis_word_is_bounded_by_its_true_frechet_jet
          U isOpen_ball (W i) (Wc i) 0 center K
        rw [len] at k
        have orig:‖iteratedFDeriv ℝ n (W i) 0‖≤C:=w i.val (tx i) 0 rfl
        exact (mul_le_mul_of_nonneg_left (k.trans orig) (ep i).le).trans_eq (by dsimp only [ε];ring)
      have z:=actualOuter_native_iterated_jet_norm_from_original_cartesian_words U isOpen_ball
        (v∘P i) (vs' i) n 0 center ((A*C)*(r i)^(-(1/2):ℝ)) (by positivity) centerWords
      exact z.trans_eq (by change (3:ℝ)^n*(A*C*(‖x‖^(-(1/2):ℝ)))=_;ring)
  let D':=D/(2:ℝ)^(-(7/5):ℝ)
  have D'0:0≤D':=div_nonneg D0 (Real.rpow_nonneg (by norm_num) _)
  have fast(i:I)(y:V)(hy:y∈U):|L i y|≤D'*(δ i)^(7/5:ℝ):=by
    have lower:r i/2≤‖P i y‖:=(rest_actual_outer_affine_annulus_comparability i.val y (rp i)
      (ball_subset_ball R2 hy)).1
    have h:=h₁ (P i y) ((le_max_right 1 S).trans_lt (pS i y hy))
    change |L i y|≤D*‖P i y‖^(-(7/5):ℝ) at h
    refine h.trans ?_
    calc
      _≤D*(r i/2)^(-(7/5):ℝ):=mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (half_pos (rp i)) lower (by norm_num)) D0
      _=_:=by
        rw [Real.div_rpow (rp i).le (by norm_num:(0:ℝ)≤2)]
        have rx:(δ i)^(7/5:ℝ)=(r i)^(-(7/5):ℝ):=by
          rw [show δ i=(r i)⁻¹ from rfl,Real.inv_rpow (rp i).le,Real.rpow_neg (rp i).le]
        rw [rx]
        dsimp only [D']
        ring
  have coarse(K:Set V)(Kc:IsCompact K)(Ks:K⊆U)(n:ℕ):
      ∃C≥0,∀i y,y∈K→‖iteratedFDeriv ℝ n (L i) y‖≤C:=by
    by_cases n0:n=0
    · subst n
      refine ⟨D',D'0,fun i y hy=>?_⟩
      rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
      exact (fast i y (Ks hy)).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_one (ds i).1.le (ds i).2 (by norm_num)) D'0).trans_eq (mul_one _))
    · obtain ⟨C,C0,w⟩:=tame K Kc Ks n
      obtain ⟨Z,Z0,pole⟩:=actualOuter_same_scaled_radial_monopole_has_uniform_physical_words μ n
      let K' := A*C+Z
      have K0:0≤K':=add_nonneg (mul_nonneg (zero_le_one.trans A1) C0) Z0
      refine ⟨(3:ℝ)^n*K',by positivity,fun i y hy=>?_⟩
      apply actualOuter_native_iterated_jet_norm_from_original_cartesian_words U isOpen_ball (L i)
        (Lc i) n y (Ks hy) K' K0
      intro J len
      have ne:J≠[]:=fun eq=>n0 (by simpa [eq] using len.symm)
      have line:=c30rTod5_the_true_cartesian_derivatives_of_a_scaled_difference_keep_only_the_original_two_graph_jets
        U isOpen_ball (W i) (M i) (Wc i) (Mc i) (ε i) (δ i) (v i.val) J (Ks hy)
      rw [actualOuter_rest_original_cartesian_words_are_same_words,shared i,line,if_neg ne]
      simp only [add_zero]
      have a:=c30rTod5_each_actual_cartesian_axis_word_is_bounded_by_its_true_frechet_jet
        U isOpen_ball (W i) (Wc i) y (Ks hy) J
      rw [len] at a
      have q:|actualGraphIteratedAxisDerivative J (M i) y|≤Z:=pole i.val (norm_pos_iff.mp (rp i))
        y (ball_subset_ball R2 (Ks hy)) J len.le
      have tri(a b:ℝ):|a-b|≤|a|+|b|:=by
        simpa only [←sub_eq_add_neg,abs_neg] using abs_add_le a (-b)
      refine (tri _ _).trans ?_
      have scale(s t:ℝ)(sp:0<s):|s*t|=s*|t|:=
        (abs_mul s t).trans (congrArg (fun b:ℝ=>b*|t|) (abs_of_pos sp))
      calc
        _ = ε i*|actualGraphIteratedAxisDerivative J (W i) y|+
              δ i*|actualGraphIteratedAxisDerivative J (M i) y|:=
          congrArg₂ (·+·) (scale (ε i) _ (ep i)) (scale (δ i) _ (ds i).1)
        _ ≤ _ :=add_le_add (mul_le_mul (eA i) (a.trans (w i.val (tx i) y hy))
          (abs_nonneg _) (zero_le_one.trans A1))
          ((mul_le_mul (ds i).2 q (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  have tSC:S'≤T':=((by linarith only [S'1]:S'≤2*S').trans (le_max_right _ _))
  have eS:ContDiffOn ℝ ∞ E (restActualExteriorOpen S'):=
    (vS.mono (fun x hx=>(le_max_right 1 S).trans_lt hx)).sub poleS
  have eScaled(n:ℕ):∃C≥0,∀x:V,T'<‖x‖→
      ‖iteratedFDeriv ℝ n (fun y=>E (actualGraphOuterDilation x (‖x‖/4) y)) 0‖≤C*‖x‖^(-(4/3):ℝ):=by
    have halfR: R/2<R:=half_lt_self Rp
    obtain ⟨C,C0,W'⟩:=
      c30rTod6_local_uniform_spatial_jets_and_a_true_subcritical_height_give_every_frechet_derivative_of_the_same_physical_roof_its_interior_rate
        (Filter.principal (univ:Set I)) δ L 0 (R/2) R (7/5) (4/3) (half_pos Rp) halfR (by norm_num)
        Lc (Filter.eventually_principal.mpr (fun i _=>ds i))
        ⟨D',D'0,Filter.eventually_principal.mpr (fun i _=>fast i)⟩ coarse n
    refine ⟨C,C0,fun x hx=>?_⟩
    let i:I:=⟨x,hx⟩
    have center':(0:V)∈closedBall 0 (R/2):=mem_closedBall_self (half_pos Rp).le
    have h:=Filter.eventually_principal.mp W' i (mem_univ _) 0 center'
    have rx:(δ i)^(4/3:ℝ)=(r i)^(-(4/3):ℝ):=by
      rw [show δ i=(r i)⁻¹ from rfl,Real.inv_rpow (rp i).le,Real.rpow_neg (rp i).le]
    rw [rx] at h
    exact h
  have X:=c30rTod5_the_actual_rough_or_Newton_height_on_the_same_affine_annuli_returns_its_every_order_cartesian_rate
    v S T' (1/2) st t1 vS baseScaled
  have Y:=c30rTod5_the_actual_rough_or_Newton_height_on_the_same_affine_annuli_returns_its_every_order_cartesian_rate
    E S' T' (4/3) tSC t1 eS eScaled
  exact ⟨(fun n=>let ⟨C,C0,law⟩:=X n;⟨T',t1,C,C0,law⟩),
    (fun n=>let ⟨C,C0,law⟩:=Y n;⟨T',t1,C,C0,law⟩)⟩

#print axioms c30rTod5_the_same_physical_harmonic_height_and_its_exact_Newton_pole_pay_both_true_all_order_cartesian_rates
end
end EMClassification.Tod4
