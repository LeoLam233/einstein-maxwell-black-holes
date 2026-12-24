import integration_tod3.PairedFluxActualOuterWeakFieldPrice

/-! C30R's original geometry already gives the weak signed electric
limit from the small slope comparison. It does not need the second
height improvement, which is reserved for the stronger growing-test
endpoint and derivatives of the conformal metric. -/
namespace EMClassification.Tod3.SwitchedFlux
open Filter Function PairedGeometry
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_outer_cross3_tendsto_zero_of_both
    {I : Type*} {l : Filter I} (u v : I→V3)
    (U : Tendsto u l (𝓝 0)) (V : Tendsto v l (𝓝 0)) :
    Tendsto (fun k=>cross3 (u k) (v k)) l (𝓝 0) := by
  apply actual_outer_sq3_to_continuous_slot_zero
  have h := (actual_outer_sq3_zero_if_vector_tends_zero u U).mul
    (actual_outer_sq3_zero_if_vector_tends_zero v V)
  simp only [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun k=>norm_sq3_nonneg _)
    (Eventually.of_forall fun k=>actual_outer_sq3_cross_le (u k) (v k))

theorem actual_outer_two_small_potential_rows_force_E_B_zero
    {I : Type*} {l : Filter I} (n : I→ℝ) (X E B dp db : I→V3)
    (p : ∀ᶠ k in l,0<n k ∧ dp k=n k • E k-cross3 (X k) (B k) ∧
      db k=(-n k) • B k-cross3 (X k) (E k))
    (small : Tendsto (fun k=>sq3 ((n k)⁻¹ • X k)) l (𝓝 0))
    (littleP : Tendsto (fun k=>sq3 ((n k)⁻¹ • dp k)) l (𝓝 0))
    (littleB : Tendsto (fun k=>sq3 ((n k)⁻¹ • db k)) l (𝓝 0)) :
    Tendsto E l (𝓝 0) ∧ Tendsto B l (𝓝 0) := by
  have C : Tendsto (fun k=>4*(sq3 ((n k)⁻¹ • dp k)+sq3 ((n k)⁻¹ • db k))) l (𝓝 0) := by
    simpa only [add_zero,mul_zero] using (littleP.add littleB).const_mul (4:ℝ)
  have s := small.eventually_le_const (by norm_num : (0:ℝ)<1/4)
  have b : ∀ᶠ k in l,sq3 (E k)+sq3 (B k)≤4*(sq3 ((n k)⁻¹ • dp k)+sq3 ((n k)⁻¹ • db k)) := by
    filter_upwards [p,s] with k P S
    exact (actual_outer_Maxwell_joint_algebra (X k) (E k) (B k) (dp k) (db k) (n k)
      P.1 P.2.1 P.2.2 S).1
  constructor
  · apply actual_outer_sq3_to_continuous_slot_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds C
      (Eventually.of_forall fun k=>norm_sq3_nonneg _)
      (b.mono fun k H=> (le_add_of_nonneg_right (norm_sq3_nonneg (B k))).trans H)
  · apply actual_outer_sq3_to_continuous_slot_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds C
      (Eventually.of_forall fun k=>norm_sq3_nonneg _)
      (b.mono fun k H=> (le_add_of_nonneg_left (norm_sq3_nonneg (E k))).trans H)

theorem actual_outer_EPlus_error_tends_to_zero_from_actual_weak_fields
    {I : Type*} {l : Filter I} (S : I→ActualPairSlot)
    (E X dp db dp₁ db₁ : I→V3) (b : I→ℝ) (aLim jLim : ℝ)
    (p : ∀ᶠ k in l,0<(S k).n ∧ dp k=(S k).n • E k-cross3 (X k) (S k).magnetic ∧
      db k=(-(S k).n) • (S k).magnetic-cross3 (X k) (E k) ∧
      dp₁ k=(S k).n • (S k).E₁-cross3 (X k) (S k).B₁ ∧
      db₁ k=(-(S k).n) • (S k).B₁-cross3 (X k) (S k).E₁)
    (small : Tendsto (fun k=>sq3 ((S k).n⁻¹ • X k)) l (𝓝 0))
    (boundP : ∃ C : ℝ,0≤C ∧ ∀ᶠ k in l,sq3 ((S k).n⁻¹ • dp k)≤C)
    (littleB : Tendsto (fun k=>sq3 ((S k).n⁻¹ • db k)) l (𝓝 0))
    (littleP₁ : Tendsto (fun k=>sq3 ((S k).n⁻¹ • dp₁ k)) l (𝓝 0))
    (littleB₁ : Tendsto (fun k=>sq3 ((S k).n⁻¹ • db₁ k)) l (𝓝 0))
    (aL : Tendsto (fun k=>(S k).a) l (𝓝 aLim)) (jL : Tendsto (fun k=>(S k).j) l (𝓝 jLim))
    (bm : Tendsto (fun k=>b k/(S k).m) l (𝓝 0)) :
    Tendsto (fun k=>EPlus (S k) (E k) (X k) (b k)-(S k).n⁻¹ • dp k) l (𝓝 0) := by
  let n := fun k=>(S k).n
  let m := fun k=>(S k).m
  let B := fun k=>(S k).magnetic
  let E₁ := fun k=>(S k).E₁
  let B₁ := fun k=>(S k).B₁
  let Y := fun k=>(n k)⁻¹ • X k
  let C := fun k=>(m k) • (S k).c
  let Z := fun k=>cross3 ((m k)⁻¹ • X k) (C k)
  let q := fun k=>(b k/m k) • C k
  have P := actual_outer_small_shift_solves_same_Maxwell_pair n X E B dp db
    (p.mono (fun _ h=>⟨h.1,h.2.1,h.2.2.1⟩)) small boundP littleB
  obtain ⟨E0,B0⟩ := actual_outer_two_small_potential_rows_force_E_B_zero n X E₁ B₁ dp₁ db₁
    (p.mono (fun _ h=>⟨h.1,h.2.2.2.1,h.2.2.2.2⟩)) small littleP₁ littleB₁
  have cL : Tendsto C l (𝓝 0) := by
    have L := P.2.add ((aL.smul B0).sub (jL.smul E0))
    simp only [smul_zero,sub_zero,add_zero] at L
    apply L.congr
    intro k
    change (S k).magnetic+qRaw (S k).a (S k).j (S k).E₁ (S k).B₁=(S k).m • (S k).c
    rw [(S k).B_exact]
    exact sub_add_cancel _ _
  have X0 : Tendsto (fun k=>(m k)⁻¹ • X k) l (𝓝 0) := by
    apply actual_outer_sq3_to_continuous_slot_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
      (Eventually.of_forall fun k=>norm_sq3_nonneg _) ?_
    filter_upwards [p] with k h
    have H := (inv_le_inv₀ (S k).m_pos h.1).2 (S k).lapse_compare
    simp only [actual_outer_sq3_scale]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr (S k).m_pos.le) H _)
      (norm_sq3_nonneg _)
  have A := actual_outer_cross3_tendsto_zero_of_both Y B (actual_outer_sq3_to_continuous_slot_zero Y small) P.2
  have Z0 := actual_outer_cross3_tendsto_zero_of_both (fun k=>(m k)⁻¹ • X k) C X0 cL
  have q0 := bm.smul cL
  have L := A.sub (q0.const_smul (1/2:ℝ)) |>.sub (Z0.const_smul (1/2:ℝ))
  simp only [smul_zero,sub_zero] at L
  apply L.congr'
  filter_upwards [p] with k P
  have hN : (S k).n≠0 := P.1.ne'
  have hM : (S k).m≠0 := (S k).m_pos.ne'
  have h : dp k=n k • E k-cross3 (X k) (B k) := P.2.1
  funext i
  simp only [Y,B,C,EPlus,EStar,h,cross3,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  fin_cases i <;> simp [n,m] <;> field_simp [hN,hM] <;> ring

theorem actual_outer_radial_EPlus_limit_from_native_tangent
    {I : Type*} {l : Filter I} (S : I→ActualPairSlot) (E X dp W : I→V3) (b : I→ℝ)
    (err : Tendsto (fun k=>EPlus (S k) (E k) (X k) (b k)-(S k).n⁻¹ • dp k) l (𝓝 0))
    (boundW : ∃ C : ℝ,0≤C ∧ ∀ᶠ k in l,sq3 (W k)≤C)
    (radial : Tendsto (fun k=>dot3 ((S k).n⁻¹ • dp k) (W k)) l (𝓝 1)) :
    Tendsto (fun k=>dot3 (EPlus (S k) (E k) (X k) (b k)) (W k)) l (𝓝 1) := by
  obtain ⟨C,C₀,CW⟩ := boundW
  let u := fun k=>EPlus (S k) (E k) (X k) (b k)-(S k).n⁻¹ • dp k
  let Z := fun k=>Real.sqrt (sq3 (u k)*C)
  have C0 : Tendsto Z l (𝓝 0) := by
    simpa only [zero_mul,Real.sqrt_zero] using
      ((actual_outer_sq3_zero_if_vector_tends_zero u err).mul_const C).sqrt
  have B : ∀ᶠ k in l,|dot3 (u k) (W k)|≤Z k := by
    filter_upwards [CW] with k h
    unfold Z
    rw [←Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((dotEuclidean_cauchy _ _).trans
      (mul_le_mul_of_nonneg_left h (norm_sq3_nonneg _)))
  have a : Tendsto (fun k=>dot3 (u k) (W k)) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [neg_zero] using C0.neg) C0 ?_ ?_
    · exact B.mono fun _ h=>(abs_le.mp h).1
    · exact B.mono fun _ h=>(abs_le.mp h).2
  have L := a.add radial
  simp only [zero_add] at L
  apply L.congr
  intro k
  unfold u dot3
  simp only [Pi.sub_apply]
  ring

#print axioms actual_outer_cross3_tendsto_zero_of_both
#print axioms actual_outer_two_small_potential_rows_force_E_B_zero
#print axioms actual_outer_EPlus_error_tends_to_zero_from_actual_weak_fields
#print axioms actual_outer_radial_EPlus_limit_from_native_tangent
end
end EMClassification.Tod3.SwitchedFlux