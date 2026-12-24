import integration_tod3.PairedFluxFourBound
import integration_tod3.PairedFluxPhysicalSides

/-! Weak exterior decay from the *same* Maxwell-potential rows.
For the compact Dirac annihilator we only need E_+ to approach the
positive radial one-form, and do not need the final improved height
or the differentiated outer flux asymptotics for growing tests. -/
namespace EMClassification.Tod3.SwitchedFlux
open Filter Function PairedGeometry
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_outer_sq3_add_le (u v : V3) : sq3 (u+v)≤2*(sq3 u+sq3 v) := by
  unfold sq3 dot3
  simp only [Pi.add_apply]
  nlinarith only [sq_nonneg (u 0-v 0),sq_nonneg (u 1-v 1),sq_nonneg (u 2-v 2)]

theorem actual_outer_sq3_sub_le (u v : V3) : sq3 (u-v)≤2*(sq3 u+sq3 v) := by
  unfold sq3 dot3
  simp only [Pi.sub_apply]
  nlinarith only [sq_nonneg (u 0+v 0),sq_nonneg (u 1+v 1),sq_nonneg (u 2+v 2)]

theorem actual_outer_sq3_cross_le (u v : V3) : sq3 (cross3 u v)≤sq3 u*sq3 v := by
  rw [cross3_Lagrange]
  exact sub_le_self _ (sq_nonneg _)

theorem actual_outer_sq3_scale (a : ℝ) (u : V3) : sq3 (a • u)=a^2*sq3 u := by
  simp only [sq3,dot3,Pi.smul_apply,smul_eq_mul]
  ring

theorem actual_outer_Maxwell_joint_algebra
    (X E B dp db : V3) (n : ℝ) (np : 0<n)
    (hp : dp=n • E-cross3 X B) (hb : db=(-n) • B-cross3 X E)
    (small : sq3 (n⁻¹ • X)≤1/4) :
    sq3 E+sq3 B≤4*(sq3 (n⁻¹ • dp)+sq3 (n⁻¹ • db)) ∧
      sq3 B≤2*(sq3 (n⁻¹ • db)+sq3 (n⁻¹ • X)*sq3 E) := by
  let Y := n⁻¹ • X
  let P := n⁻¹ • dp
  let Q := (-n⁻¹) • db
  have YB : E=P+cross3 Y B := by
    unfold P
    rw [hp]
    funext i
    simp only [Y,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,cross3]
    fin_cases i <;> simp <;> field_simp [np.ne'] <;> ring
  have YE : B=Q-cross3 Y E := by
    unfold Q
    rw [hb]
    funext i
    simp only [Y,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,cross3]
    fin_cases i <;> simp <;> field_simp [np.ne'] <;> ring
  have e₀ : sq3 E≤2*(sq3 P+sq3 Y*sq3 B) := by
    nth_rw 1 [YB]
    exact (actual_outer_sq3_add_le _ _).trans (by linarith only [actual_outer_sq3_cross_le Y B])
  have b₀ : sq3 B≤2*(sq3 Q+sq3 Y*sq3 E) := by
    nth_rw 1 [YE]
    exact (actual_outer_sq3_sub_le _ _).trans (by linarith only [actual_outer_sq3_cross_le Y E])
  have Xs : sq3 Y≤1/4 := small
  have N := mul_le_mul_of_nonneg_right Xs (add_nonneg (norm_sq3_nonneg E) (norm_sq3_nonneg B))
  have q : sq3 Q=sq3 (n⁻¹ • db) := by
    unfold Q
    rw [actual_outer_sq3_scale,actual_outer_sq3_scale,neg_sq]
  rw [q] at b₀
  refine ⟨?_,b₀⟩
  change sq3 E+sq3 B≤4*(sq3 P+sq3 (n⁻¹ • db))
  nlinarith only [N,e₀,b₀]

theorem actual_outer_sq3_component_le (w : V3) (i : Fin 3) : (w i)^2≤sq3 w := by
  unfold sq3 dot3
  fin_cases i
  · change (w 0)^2≤_
    nlinarith only [sq_nonneg (w 1),sq_nonneg (w 2)]
  · change (w 1)^2≤_
    nlinarith only [sq_nonneg (w 0),sq_nonneg (w 2)]
  · change (w 2)^2≤_
    nlinarith only [sq_nonneg (w 0),sq_nonneg (w 1)]

theorem actual_outer_sq3_to_continuous_slot_zero
    {I : Type*} {l : Filter I} (v : I→V3) (H : Tendsto (fun k=>sq3 (v k)) l (𝓝 0)) :
    Tendsto v l (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have L : Tendsto (fun k=>Real.sqrt (sq3 (v k))) l (𝓝 0) := by simpa only [Real.sqrt_zero] using H.sqrt
  have R : Tendsto (fun k=> -Real.sqrt (sq3 (v k))) l (𝓝 0) := by simpa only [neg_zero] using L.neg
  have F (k : I) : |v k i|≤Real.sqrt (sq3 (v k)) := by
    have P := Real.sqrt_le_sqrt (actual_outer_sq3_component_le (v k) i)
    rwa [Real.sqrt_sq_eq_abs] at P
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' R L
    (Eventually.of_forall (fun k=>(abs_le.mp (F k)).1))
    (Eventually.of_forall (fun k=>(abs_le.mp (F k)).2))

theorem actual_outer_sq3_zero_if_vector_tends_zero
    {I : Type*} {l : Filter I} (v : I→V3) (H : Tendsto v l (𝓝 0)) :
    Tendsto (fun k=>sq3 (v k)) l (𝓝 0) := by
  have T (i : Fin 3) : Tendsto (fun k=>v k i) l (𝓝 0) := (tendsto_pi_nhds.mp H) i
  simpa only [sq3,dot3,mul_zero,add_zero] using
    (((T 0).mul (T 0)).add ((T 1).mul (T 1))).add ((T 2).mul (T 2))

theorem actual_outer_small_shift_solves_same_Maxwell_pair
    {I : Type*} {l : Filter I} (n : I→ℝ) (X E B dp db : I→V3)
    (p : ∀ᶠ k in l,0<n k ∧ dp k=n k • E k-cross3 (X k) (B k) ∧
      db k=(-n k) • B k-cross3 (X k) (E k))
    (small : Tendsto (fun k=>sq3 ((n k)⁻¹ • X k)) l (𝓝 0))
    (boundD : ∃ C : ℝ,0≤C ∧ ∀ᶠ k in l,sq3 ((n k)⁻¹ • dp k)≤C)
    (littleD : Tendsto (fun k=>sq3 ((n k)⁻¹ • db k)) l (𝓝 0)) :
    (∃ C : ℝ,0≤C ∧ ∀ᶠ k in l,sq3 (E k)≤C) ∧ Tendsto B l (𝓝 0) := by
  obtain ⟨C,C₀,Cb⟩ := boundD
  have s := small.eventually_le_const (show (0:ℝ)<1/4 by norm_num)
  have d := littleD.eventually_le_const (show (0:ℝ)<1 by norm_num)
  have q : ∀ᶠ k in l,sq3 (E k)≤4*(C+1) := by
    filter_upwards [p,s,d,Cb] with k P S D C
    have Q := (actual_outer_Maxwell_joint_algebra (X k) (E k) (B k) (dp k) (db k) (n k)
      P.1 P.2.1 P.2.2 S).1
    linarith only [Q,D,C,norm_sq3_nonneg (B k)]
  refine ⟨⟨4*(C+1),by positivity,q⟩,actual_outer_sq3_to_continuous_slot_zero B ?_⟩
  have L : Tendsto (fun k=>2*(sq3 ((n k)⁻¹ • db k)+sq3 ((n k)⁻¹ • X k)*(4*(C+1)))) l (𝓝 0) := by
    simpa only [mul_zero,zero_mul,add_zero] using (littleD.add (small.mul_const (4*(C+1)))).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds L
    (Eventually.of_forall fun k=>norm_sq3_nonneg (B k)) ?_
  filter_upwards [p,s,q] with k P S Q
  have R := (actual_outer_Maxwell_joint_algebra (X k) (E k) (B k) (dp k) (db k) (n k)
    P.1 P.2.1 P.2.2 S).2
  exact R.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left Q (norm_sq3_nonneg ((n k)⁻¹ • X k)))) (by norm_num))

#print axioms actual_outer_Maxwell_joint_algebra
#print axioms actual_outer_sq3_to_continuous_slot_zero
#print axioms actual_outer_small_shift_solves_same_Maxwell_pair
end
end EMClassification.Tod3.SwitchedFlux