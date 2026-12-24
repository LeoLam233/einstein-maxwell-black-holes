import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_FINITE_SLOT_SMOOTH_COEFFICIENT_PURE_WORDS_R2

/-! Aggregate *the same* physical slots over finitely many spatial words. A variable
Ernst parameter is inert under spatial derivatives. In particular its zeroth value
is not incorrectly required to decay, and fast rows retain their log weight. -/
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Tod4 Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem one_price_for_all_original_end_parameters_and_all_finitely_many_true_spatial_derivatives_of_the_same_written_slots
    {I B:Type*} [Fintype I] (F:B→SpaceModel→I→ℝ) (S:ℝ) (m k:ℕ) (w:SpaceModel→ℝ)
    (wp:∀x:SpaceModel,1≤‖x‖→0≤w x)
    (sm:∀b,ContDiffOn ℝ ∞ (F b) (restActualExteriorOpen S))
    (words:∀(i:I)(W:List Ix3),m≤W.length→∃t≥1,∃a≥0,∀(b:B)(x:SpaceModel),t<‖x‖→
      |restTrueCartesianIterated W (fun y=>F b y i) x|≤a*w x/‖x‖^(W.length+k)) (N:ℕ) :
    ∃t≥S,1≤t ∧ ∃A≥1,∀(b:B)(x:SpaceModel),t<‖x‖→∀(j:ℕ),m≤j→j≤N→
      ‖iteratedFDeriv ℝ j (F b) x‖≤A*w x/‖x‖^(j+k) := by
  classical
  let J:=I×(Σ j:Fin (N+1),Fin j.val→Ix3)
  let W:J→List Ix3:=fun i=>List.ofFn i.2.2
  have all (i:J):∃t≥1,∃a≥0,m≤(W i).length→∀(b:B)(x:SpaceModel),t<‖x‖→
      |restTrueCartesianIterated (W i) (fun y=>F b y i.1) x|≤a*w x/‖x‖^((W i).length+k) := by
    by_cases ok:m≤(W i).length
    · obtain ⟨t,ht,a,ha,h⟩:=words i.1 (W i) ok
      exact ⟨t,ht,a,ha,fun _=>h⟩
    · exact ⟨1,le_rfl,0,le_rfl,fun h=>False.elim (ok h)⟩
  choose t ht a ha prices using all
  let r:=max 1 S+∑i:J,t i
  let b₀:=∑i:J,a i
  have bpos:0≤b₀:=Finset.sum_nonneg fun i _=>ha i
  let A:=1+(3:ℝ)^N*b₀
  have a1:1≤A:=le_add_of_nonneg_right (by positivity)
  have ht0(i:J):0≤t i:=zero_le_one.trans (ht i)
  have rs:max 1 S≤r:=le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>ht0 i)
  refine ⟨r,(le_max_right _ _).trans rs,(le_max_left _ _).trans rs,A,a1,?_⟩
  intro b x hx j lower high
  have x1:1≤‖x‖:=((le_max_left _ _).trans rs).trans hx.le
  have yu:x∈restActualExteriorOpen S:=((le_max_right _ _).trans rs).trans_lt hx
  have pw:=wp x x1
  let K:=b₀*w x/‖x‖^(j+k)
  have kp:0≤K:=by positivity
  have entry (i:I)(word:List Ix3)(len:word.length=j) :
      |restTrueCartesianIterated word (fun y=>F b y i) x|≤K := by
    let e:J:=(i,⟨⟨word.length,Nat.lt_succ_of_le (len ▸ high)⟩,word.get⟩)
    have we:W e=word:=List.ofFn_get word
    have eT:t e≤r:=(Finset.single_le_sum (fun l _=>ht0 l) (Finset.mem_univ e)).trans
        (le_add_of_nonneg_left (zero_le_one.trans (le_max_left _ _)))
    have eb:a e≤b₀:=Finset.single_le_sum (fun l _=>ha l) (Finset.mem_univ e)
    have bound:=prices e (by rwa [we,len]) b x (eT.trans_lt hx)
    rw [we,len] at bound
    exact bound.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right eb pw) (pow_nonneg (norm_nonneg _) _))
  have hd:‖iteratedFDeriv ℝ j (F b) x‖≤(3:ℝ)^j*K := by
    apply actualOuter_uniform_native_finite_slot_jet_budget (F b) x j _ (by positivity)
      (contDiffAt_pi.mp ((sm b).contDiffAt ((rest_actual_exterior_isOpen S).mem_nhds yu)))
    intro i
    have c:ContDiffOn ℝ ∞ (fun y=>F b y i) (restActualExteriorOpen S):=
      (ContinuousLinearMap.proj i:(I→ℝ)→L[ℝ]ℝ).contDiff.comp_contDiffOn (sm b)
    exact actualOuter_native_iterated_jet_norm_from_original_cartesian_words _ (rest_actual_exterior_isOpen S)
      _ c j x yu _ kp (entry i)
  have ab:(3:ℝ)^j*b₀≤A:=(mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) high) bpos).trans
    (le_add_of_nonneg_left zero_le_one)
  apply hd.trans
  change (3:ℝ)^j*(b₀*w x/‖x‖^(j+k))≤_
  rw [←mul_div_assoc,←mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ab pw) (pow_nonneg (norm_nonneg _) _)

#print axioms one_price_for_all_original_end_parameters_and_all_finitely_many_true_spatial_derivatives_of_the_same_written_slots
end
end EMClassification.C30RSeatEnds
