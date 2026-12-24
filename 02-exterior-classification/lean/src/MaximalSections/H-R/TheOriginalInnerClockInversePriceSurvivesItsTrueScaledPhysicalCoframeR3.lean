import C30RTod5TheActualOuterAndInnerTailLimitsSupplyTheWholeAnnularClockPricesR4
import C30RTod5TrueScaledAnnuliKeepTheirOwnTemporalClockAndNativeUnitsR3
import TOD4_HORIZONTAL_SHARP_ACTUAL_CONGRUENCE_R3

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

abbrev C30RTod5ActualClockPair := (Matrix Ix4 Ix4 ℝ)×(Ix4→ℝ)

def c30rTod5ActualClockDualSquare (G : Matrix Ix4 Ix4 ℝ) (dt : Ix4→ℝ) : ℝ :=
  frameTwoEval G⁻¹ dt dt

/-- The dual square is read on the actual scaled four-dimensional
physical coframe, including its time-space shear. The statement
does not require a diagonal angle map or that the time differential
is again the first coordinate covector. -/
theorem c30rTod5_the_true_physical_scaled_chart_preserves_its_original_dual_clock_square
    (g G J : Matrix Ix4 Ix4 ℝ) (T : Ix4→ℝ)
    (gu : IsUnit g.det) (Gu : IsUnit G.det) (Ju : IsUnit J.det)
    (gG : G=J.transpose*g*J) :
    c30rTod5ActualClockDualSquare g T=c30rTod5ActualClockDualSquare G (J.transpose *ᵥ T) := by
  have L : J.transpose*g=G*J⁻¹ := by
    calc
      J.transpose*g=(J.transpose*g)*(1:Matrix Ix4 Ix4 ℝ) := by rw [Matrix.mul_one]
      _=(J.transpose*g)*(J*J⁻¹) := by rw [Matrix.mul_nonsing_inv J Ju]
      _=G*J⁻¹ := by rw [gG]; simp only [Matrix.mul_assoc]
  have R : (J*G⁻¹*J.transpose)*g=1 := by
    rw [Matrix.mul_assoc (J*G⁻¹),L,←Matrix.mul_assoc,Matrix.mul_assoc J,
      Matrix.nonsing_inv_mul G Gu,Matrix.mul_one,Matrix.mul_nonsing_inv J Ju]
  have i : g⁻¹=J*G⁻¹*J.transpose := by
    calc
      g⁻¹=1*g⁻¹ := by rw [Matrix.one_mul]
      _=((J*G⁻¹*J.transpose)*g)*g⁻¹ := by rw [R]
      _=J*G⁻¹*J.transpose := by rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv g gu,Matrix.mul_one]
  unfold c30rTod5ActualClockDualSquare
  rw [i]
  have v := frameTwoEval_pull J.transpose G⁻¹ T T
  simpa only [Matrix.transpose_transpose] using v

theorem c30rTod5_the_true_physical_scaled_clock_keeps_its_inverse_square_price_without_losing_any_angular_rows
    (g G J : Matrix Ix4 Ix4 ℝ) (T : Ix4→ℝ) (r : ℝ)
    (gu : IsUnit g.det) (Gu : IsUnit G.det) (Ju : IsUnit J.det)
    (gG : G=J.transpose*g*J) :
    r^2*c30rTod5ActualClockDualSquare g T=
      c30rTod5ActualClockDualSquare G (r • (J.transpose *ᵥ T)) := by
  rw [c30rTod5_the_true_physical_scaled_chart_preserves_its_original_dual_clock_square g G J T gu Gu Ju gG]
  unfold c30rTod5ActualClockDualSquare
  rw [frameTwoEval_smul_left,frameTwoEval_smul_right]
  ring

/-- A true positive width of timelike dual clocks in the normalized
inner frame gives the needed original g^{00} divergence. Keeping
the same physical scale, rather than estimating an arbitrary
coordinate norm of the original clock, avoids any boost loss. -/
theorem c30rTod5_the_real_normalized_inner_clock_negative_margin_forces_its_own_old_inverse_time_to_diverge
    {X : Type*} (l : Filter X) (g G J : X→Matrix Ix4 Ix4 ℝ)
    (r : X→ℝ) (η : ℝ) (ηp : 0<η)
    (r0 : Tendsto r l (𝓝 0)) (rp : ∀ᶠ x in l,0<r x)
    (field : ∀ᶠ x in l,IsUnit (g x).det ∧ IsUnit (G x).det ∧ IsUnit (J x).det ∧
      G x=(J x).transpose*g x*J x)
    (price : ∀ᶠ x in l,
      c30rTod5ActualClockDualSquare (G x) (r x • ((J x).transpose *ᵥ stationTime))≤ -η) :
    Tendsto (fun x=>((g x)⁻¹) 0 0) l atBot := by
  have I (B : Matrix Ix4 Ix4 ℝ) :
      c30rTod5ActualClockDualSquare B stationTime=(B⁻¹) 0 0 := by
    unfold c30rTod5ActualClockDualSquare frameTwoEval
    simp only [Matrix.mulVec,dotProduct,stationTime,Fin.sum_univ_succ,Fin.succ_ne_zero,ite_true,if_false,
      zero_mul,mul_zero,one_mul,mul_one,Finset.sum_const_zero,add_zero]
  apply tendsto_atBot.mpr
  intro b
  let C := max 1 (-b)
  have Cp : 0<C := one_pos.trans_le (le_max_left _ _)
  let d := Real.sqrt (η/C)
  have dp : 0<d := Real.sqrt_pos.mpr (div_pos ηp Cp)
  have rd : ∀ᶠ x in l,r x<d := r0.eventually (Iio_mem_nhds dp)
  filter_upwards [rp,rd,field,price] with x p q F X
  have S := c30rTod5_the_true_physical_scaled_clock_keeps_its_inverse_square_price_without_losing_any_angular_rows
    (g x) (G x) (J x) stationTime (r x) F.1 F.2.1 F.2.2.1 F.2.2.2
  rw [I] at S
  rw [←S] at X
  have R : (r x)^2<η/C := by
    have a := sq_lt_sq' (by linarith only [dp,p]) q
    rwa [Real.sq_sqrt (div_nonneg ηp.le Cp.le)] at a
  have e : (r x)^2*C<η := (lt_div_iff₀ Cp).mp R
  have lx : ((g x)⁻¹) 0 0≤ -C := by
    by_contra! a
    have n := mul_lt_mul_of_pos_left a (sq_pos_of_pos p)
    nlinarith only [X,n,e]
  exact lx.trans (by rw [neg_le]; exact le_max_right _ _)

/-- Uniform openness for the pair of actual scaled Gram and actual
scaled clock covector. A compact family of model frames buys a
single strict inverse-clock price in its own real normalization.
Neither the ordinary-gauge determinant nor the model clock alone
is used as a substitute for the inverse quadratic form. -/
theorem c30rTod5_one_compact_inner_model_clock_room_pays_the_same_scaled_physical_inverse_margin
    {B : Type*} [TopologicalSpace B] (K : Set B) (KC : IsCompact K)
    (P : B→C30RTod5ActualClockPair) (Pc : ContinuousOn P K)
    (valid : ∀ x∈K,(P x).1.det<0 ∧ c30rTod5ActualClockDualSquare (P x).1 (P x).2<0) :
    ∃ η>0,∃ ε>0,∀ x∈K,∀ R : C30RTod5ActualClockPair,dist R (P x)<ε→
      R.1.det<0 ∧ c30rTod5ActualClockDualSquare R.1 R.2≤ -η := by
  let Δ (A : C30RTod5ActualClockPair) := A.1.det
  let U := Δ ⁻¹' Iio 0
  have dc : Continuous Δ := (by fun_prop :
    Continuous (fun m : Matrix Ix4 Ix4 ℝ=>m.det)).comp continuous_fst
  have Uo : IsOpen U := isOpen_Iio.preimage dc
  let n (A : C30RTod5ActualClockPair) := frameTwoEval A.1.adjugate A.2 A.2
  have continuousAdj (i j : Ix4) :
      Continuous (fun A : C30RTod5ActualClockPair=>A.1.adjugate i j) := by
    simp_rw [Matrix.adjugate_apply]
    apply (by fun_prop : Continuous (fun m : Matrix Ix4 Ix4 ℝ=>m.det)).comp
    apply continuous_pi
    intro k
    apply continuous_pi
    intro l
    by_cases E : k=j
    · simp only [Matrix.updateRow_apply,E,if_true]
      exact continuous_const
    · simp only [Matrix.updateRow_apply,E,if_false]
      exact (continuous_apply l).comp ((continuous_apply k).comp continuous_fst)
  have nc : Continuous n := by
    change Continuous (fun p : C30RTod5ActualClockPair=>frameTwoEval p.1.adjugate p.2 p.2)
    simp only [frameTwoEval,dotProduct,Matrix.mulVec,Finset.mul_sum]
    exact continuous_finset_sum _ (fun i _=>continuous_finset_sum _ (fun j _=>
      ((continuous_apply i).comp continuous_snd).mul
        ((continuousAdj i j).mul ((continuous_apply j).comp continuous_snd))))
  let square (A : C30RTod5ActualClockPair) := c30rTod5ActualClockDualSquare A.1 A.2
  have same (A : C30RTod5ActualClockPair) : square A=(Δ A)⁻¹*n A := by
    unfold square c30rTod5ActualClockDualSquare
    rw [Matrix.inv_def,Ring.inverse_eq_inv]
    unfold frameTwoEval
    rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
    rfl
  have sc : ContinuousOn square U :=
    ((dc.continuousOn.inv₀ (fun _ h=>ne_of_lt h)).mul nc.continuousOn).congr (fun A _=>same A)
  have pU : MapsTo P K U := fun x X=>(valid x X).1
  by_cases N : K.Nonempty
  · obtain ⟨x₀,X₀,m⟩ := KC.exists_isMaxOn N (sc.comp Pc pU)
    have M : square (P x₀)<0 := (valid x₀ X₀).2
    let η := -square (P x₀)/2
    have ηp : 0<η := by dsimp only [η]; linarith only [M]
    let V := U∩square ⁻¹' Iio (-η)
    have Vo : IsOpen V := sc.isOpen_inter_preimage Uo isOpen_Iio
    have Vp : P '' K⊆V := by
      rintro _ ⟨x,X,rfl⟩
      refine ⟨pU X,?_⟩
      have h : square (P x)≤square (P x₀) := m X
      change square (P x)< -η
      dsimp only [η]
      linarith only [h,M]
    obtain ⟨ε,εp,band⟩ := (KC.image_of_continuousOn Pc).exists_thickening_subset_open Vo Vp
    refine ⟨η,ηp,ε,εp,?_⟩
    intro x X R D
    have H := band ((ball_subset_thickening (mem_image_of_mem P X) ε) (mem_ball.mpr D))
    exact ⟨H.1,(show square R< -η from H.2).le⟩
  · exact ⟨1,one_pos,1,one_pos,fun x X=>False.elim (N ⟨x,X⟩)⟩

/-- The exact inverse norm of (a(du-dv)) in the original two
normalized null axes is negative. The angular rows are the real
orthogonal screen, so it is not necessary to invert or diagonalize
them to compute this entry. -/
theorem c30rTod5_the_original_normalized_double_null_axes_pay_the_exact_dual_clock_square
    (G : Matrix Ix4 Ix4 ℝ) (m a : ℝ) (mp : 0<m) (d : G.det<0)
    (g₀ : ∀ i,G i 0=if i=1 then m else 0)
    (g₁ : ∀ i,G i 1=if i=0 then m else 0) :
    let T : Ix4→ℝ := fun i=>if i=0 then a else if i=1 then -a else 0
    c30rTod5ActualClockDualSquare G T= -2*a^2/m := by
  intro T
  let V : Ix4→ℝ := fun i=>if i=0 then -a/m else if i=1 then a/m else 0
  have e (i : Ix4) : (G *ᵥ V) i=G i 0*(-a/m)+G i 1*(a/m) := by
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,V]
  have r : G *ᵥ V=T := by
    funext i
    rw [e,g₀,g₁]
    fin_cases i <;> simp [T] <;> field_simp [mp.ne'] <;> ring
  have solve : G⁻¹ *ᵥ T=V := by
    rw [←r,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr d.ne),Matrix.one_mulVec]
  unfold c30rTod5ActualClockDualSquare frameTwoEval
  rw [solve]
  simp [dotProduct,Fin.sum_univ_succ,T,V]
  ring

/-- On the same compact balanced angle body the nondegenerate
clock has a strict absolute, not merely relative, inverse price.
An actual perturbing scaled coframe and the original radial
normalization transport it to the very same original inverse
time slot everywhere along the deep tail. -/
theorem c30rTod5_one_actual_balanced_double_null_clock_with_its_compact_physical_axis_limit_makes_the_true_original_inverse_time_diverge
    {Y X : Type*} [TopologicalSpace Y] (K : Set Y) (KC : IsCompact K)
    (A : Y→Matrix Ix4 Ix4 ℝ) (m a : Y→ℝ)
    (modelC : ContinuousOn
      (fun y=> (A y,fun i : Ix4=>if i=0 then a y else if i=1 then -a y else 0)) K)
    (phys : ∀ y∈K,
      (A y).det<0 ∧ 0<m y ∧ a y≠0 ∧
      (∀ i,A y i 0=if i=1 then m y else 0) ∧ (∀ i,A y i 1=if i=0 then m y else 0))
    (l : Filter X) (g G J : X→Matrix Ix4 Ix4 ℝ) (ρ : X→ℝ)
    (r0 : Tendsto ρ l (𝓝 0)) (rp : ∀ᶠ x in l,0<ρ x)
    (field : ∀ᶠ x in l,IsUnit (g x).det ∧ IsUnit (G x).det ∧ IsUnit (J x).det ∧
      G x=(J x).transpose*g x*J x)
    (approx : ∀ ε>0,∀ᶠ x in l,∃ y∈K,
      dist (G x,ρ x • ((J x).transpose *ᵥ stationTime))
        (A y, fun i : Ix4=>if i=0 then a y else if i=1 then -a y else 0)<ε) :
    Tendsto (fun x=>((g x)⁻¹) 0 0) l atBot := by
  let P (y : Y) : C30RTod5ActualClockPair :=
    (A y,fun i=>if i=0 then a y else if i=1 then -a y else 0)
  have valid (y : Y) (h : y∈K) :
      (P y).1.det<0 ∧ c30rTod5ActualClockDualSquare (P y).1 (P y).2<0 := by
    obtain ⟨d,mp,ap,g₀,g₁⟩ := phys y h
    refine ⟨d,?_⟩
    change c30rTod5ActualClockDualSquare (A y) _<0
    rw [c30rTod5_the_original_normalized_double_null_axes_pay_the_exact_dual_clock_square (A y) (m y) (a y) mp d g₀ g₁]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero ap)) mp
  obtain ⟨η,ηp,ε,εp,price⟩ :=
    c30rTod5_one_compact_inner_model_clock_room_pays_the_same_scaled_physical_inverse_margin K KC P modelC valid
  apply c30rTod5_the_real_normalized_inner_clock_negative_margin_forces_its_own_old_inverse_time_to_diverge
    l g G J ρ η ηp r0 rp field
  filter_upwards [approx ε εp] with x hx
  obtain ⟨y,Y,X⟩ := hx
  exact (price y Y _ X).2


end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_true_physical_scaled_chart_preserves_its_original_dual_clock_square
#print axioms EMClassification.Tod4.c30rTod5_the_real_normalized_inner_clock_negative_margin_forces_its_own_old_inverse_time_to_diverge
#print axioms EMClassification.Tod4.c30rTod5_one_compact_inner_model_clock_room_pays_the_same_scaled_physical_inverse_margin

#print axioms EMClassification.Tod4.c30rTod5_the_original_normalized_double_null_axes_pay_the_exact_dual_clock_square
#print axioms EMClassification.Tod4.c30rTod5_one_actual_balanced_double_null_clock_with_its_compact_physical_axis_limit_makes_the_true_original_inverse_time_diverge
