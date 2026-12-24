import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_COMPACT_COMPOSITION_LOCAL_WEIGHT_POWER
import TOD4_GRAPH_ACTUAL_NATIVE_MULTILINEAR_PRICE_FROM_CARTESIAN_WORDS_R4
import TOD4_GRAPH_ACTUAL_REST_CARTESIAN_ALL_WEIGHTED_RATE_LEIBNIZ_R3

open Set Filter Function Metric
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic
noncomputable section

/-- All physical coordinate reads of a finite parameter family give
a uniform single-radius budget for each finite order, with genuine
Fréchet norms and pure decay (the field itself may stay bounded). -/
theorem actualOuter_same_native_finite_slots_have_joint_pure_Frechet_rates
    {I : Type*} [Fintype I] (f : SpaceModel→I→ℝ) (S : ℝ)
    (C : ContDiffOn ℝ ∞ f (restActualExteriorOpen S)) (N : ℕ)
    (R : ∀ i,actualOuterAllCartesianWeightedRates (fun x=>f x i) 0 (fun _=>1)) :
    ∃ A≥1,∃ t≥S,1≤t ∧ ∀ x : SpaceModel,t<‖x‖→∀ j,1≤j→j≤N→
      ‖iteratedFDeriv ℝ j f x‖≤(A/‖x‖)^j := by
  classical
  let J := I×(Σ j : Fin (N+1),Fin j.val→Ix3)
  let w : J→List Ix3 := fun i=>List.ofFn i.2.2
  have H (i : J) := R i.1 (w i)
  choose t t1 k k0 P using H
  let r := max 1 S+∑ i : J,t i
  let b := ∑ i : J,k i
  let A := 1+(3:ℝ)^N*b
  have B0 : 0≤b := Finset.sum_nonneg (fun i _=>k0 i)
  have a1 : 1≤A := le_add_of_nonneg_right (by positivity)
  have tr : ∀ i,0≤t i := fun i=>zero_le_one.trans (t1 i)
  have sr : max 1 S≤r := le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>tr i)
  refine ⟨A,a1,r,(le_max_right _ _).trans sr,(le_max_left _ _).trans sr,fun x X j j1 jN=>?_⟩
  have Y : x∈restActualExteriorOpen S := ((le_max_right _ _).trans sr).trans_lt X
  have X1 : 1≤‖x‖ := ((le_max_left _ _).trans sr).trans X.le
  have xp : 0<‖x‖ := zero_lt_one.trans_le X1
  let K := (3:ℝ)^j*(b/‖x‖^j)
  have R0 : 0≤b/‖x‖^j := by positivity
  have KS : 0≤K := by positivity
  have slot (i : I) (W : List Ix3) (Wj : W.length=j) :
      |restTrueCartesianIterated W (fun y=>f y i) x|≤b/‖x‖^j := by
    let a : J := (i,⟨⟨W.length,Nat.lt_succ_of_le (by simpa only [Wj] using jN)⟩,W.get⟩)
    have wW : w a=W := List.ofFn_get W
    have atL : t a≤r :=
      (Finset.single_le_sum (fun i _=>tr i) (Finset.mem_univ a)).trans
        (le_add_of_nonneg_left (zero_le_one.trans (le_max_left _ _)))
    have bk : k a≤b := Finset.single_le_sum (fun i _=>k0 i) (Finset.mem_univ a)
    have h := (P a x (atL.trans_lt X))
    rw [wW,Wj,add_zero,mul_one] at h
    exact h.trans (div_le_div_of_nonneg_right bk (pow_nonneg xp.le _))
  have all : ‖iteratedFDeriv ℝ j f x‖≤K := by
    apply actualOuter_uniform_native_finite_slot_jet_budget f x j K KS
      (contDiffAt_pi.mp (C.contDiffAt ((rest_actual_exterior_isOpen S).mem_nhds Y)))
    intro i
    have Ci : ContDiffOn ℝ ∞ (fun y=>f y i) (restActualExteriorOpen S) :=
      (ContinuousLinearMap.proj i : (I→ℝ)→L[ℝ]ℝ).contDiff.comp_contDiffOn C
    exact actualOuter_native_iterated_jet_norm_from_original_cartesian_words _ (rest_actual_exterior_isOpen S)
      _ Ci j x Y _ R0 (fun W Wj=>slot i W Wj)
  apply all.trans
  have A' : (3:ℝ)^j*b≤A^j := by
    calc
      _≤(3:ℝ)^N*b := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) jN) B0
      _≤A := le_add_of_nonneg_left zero_le_one
      _=A^1 := (pow_one A).symm
      _≤A^j := pow_le_pow_right₀ a1 j1
  rw [div_pow]
  simpa only [K,mul_div_assoc] using div_le_div_of_nonneg_right A' (pow_nonneg xp.le j)

set_option maxHeartbeats 1000000 in
/-- A true smooth coefficient of the same finite written field
inherits every real Cartesian differentiated order with its own
pure radial price; no independently chosen field is extended. -/
theorem actualOuter_same_native_smooth_compact_coefficient_has_pure_all_words
    {I : Type*} [Fintype I] (f : SpaceModel→I→ℝ) (S : ℝ)
    (C : ContDiffOn ℝ ∞ f (restActualExteriorOpen S))
    (R : ∀ i,actualOuterAllCartesianWeightedRates (fun x=>f x i) 0 (fun _=>1))
    (G : (I→ℝ)→ℝ) (O K : Set (I→ℝ)) (Oo : IsOpen O) (Kc : IsCompact K) (KO : K⊆O)
    (GS : ContDiffOn ℝ ∞ G O)
    (M : MapsTo f (restActualExteriorOpen S) K) :
    actualOuterAllCartesianWeightedRates (G∘f) 0 (fun _=>1) := by
  intro W
  let n := W.length
  let U := restActualExteriorOpen S
  have Uo : IsOpen U := rest_actual_exterior_isOpen S
  have comp : ContDiffOn ℝ ∞ (G∘f) U := GS.comp C (M.mono_right KO)
  obtain ⟨A,A1,t,tS,t1,P⟩ := actualOuter_same_native_finite_slots_have_joint_pure_Frechet_rates f S C n R
  obtain ⟨D,D0,B⟩ := actualOuter_native_compact_composition_pays_pointwise_radial_powers
    (E:=SpaceModel) G O K Oo Kc KO GS n
  refine ⟨t,t1,n.factorial*D*A^n,by positivity,fun x X=>?_⟩
  have xU : x∈U := tS.trans_lt X
  have F := B f U x (A/‖x‖) Uo xU (M xU) (M.mono_right KO) C (P x X)
  have read := actualOuter_actual_cartesian_word_reads_multilinear_jet U Uo (G∘f) comp n W.get x xU
  rw [List.ofFn_get,←actualOuter_rest_original_cartesian_words_are_same_words] at read
  have op := (iteratedFDeriv ℝ n (G∘f) x).le_opNorm (fun j=>endUnitAxis (W.get j))
  rw [read,Real.norm_eq_abs] at op
  have E : (∏ j : Fin n,‖endUnitAxis (W.get j)‖)=1 := by
    apply Finset.prod_eq_one
    intro i _
    rw [endUnitAxis_basis]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one _
  rw [E,mul_one] at op
  exact (op.trans F).trans_eq (by rw [div_pow,add_zero,mul_one,mul_div_assoc])

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_native_finite_slots_have_joint_pure_Frechet_rates
#print axioms EMClassification.Tod4.actualOuter_same_native_smooth_compact_coefficient_has_pure_all_words

