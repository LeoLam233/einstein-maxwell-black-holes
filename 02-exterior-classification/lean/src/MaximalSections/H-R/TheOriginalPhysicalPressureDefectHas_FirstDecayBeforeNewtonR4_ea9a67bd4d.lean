import TOD4_GRAPH_ACTUAL_OUTER_SAME_PRESSURE_QUADRATIC_FIRST_JET_R10
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_ANNULAR_LOG_TAIL_POWER_PAYMENTS
import C30RTod5TheSameAnnulusAmplitudePaysTheActualUniformPressureChamberWithItsOriginalOpticalRadiusR2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000

/-- At this step a single radial power of the inverse metric's
derivative suffices.  Each of the two velocity factors already pays
three half-powers, so no strict log-to-pure improvement of the metric
coefficient is invoked. -/
theorem c30rTod5_the_true_optical_quadratic_first_price_needs_only_one_inverse_derivative_radial_power
    (A : SpatialCov2) (B : SpaceModel→ℝ) (V : SpaceModel→Ix3→ℝ)
    (x : SpaceModel) (k : Ix3) (K : ℝ) (K0 : 0≤K) (x1 : 1≤‖x‖)
    (bD : DifferentiableAt ℝ B x)
    (aD : ∀ i j,DifferentiableAt ℝ (fun y=>A y i j) x)
    (vD : ∀ i,DifferentiableAt ℝ (fun y=>V y i) x) :
    let r := ‖x‖
    let d := fun f=>normCutSpatialPartial f x k
    |B x|≤K*r^(2:ℝ) → |d B|≤K*r^(1:ℝ) →
    (∀ i j,|A x i j|≤K*r^(0:ℝ)) →
    (∀ i j,|d (fun y=>A y i j)|≤K*r^(-1:ℝ)) →
    (∀ i,|V x i|≤K*r^(-(3/2):ℝ)) →
    (∀ i,|d (fun y=>V y i)|≤K*r^(-(5/2):ℝ)) →
    |d (actualOuterSamePressureQuadratic A B V)|≤36*K^4*r^(-2:ℝ) := by
  intro r d hb hbd ha had hv hvd
  have r0 : 0<r := zero_lt_one.trans_le x1
  let C := K^4*r^(-2:ℝ)
  have prod (a b c d : ℝ) (p q s t : ℝ)
      (gain : p+q+s+t≤(-2:ℝ))
      (A : |a|≤K*r^p) (B : |b|≤K*r^q) (E : |c|≤K*r^s) (F : |d|≤K*r^t) :
      |a*b*c*d|≤C := by
    have g (n : ℝ) : 0≤K*r^n := mul_nonneg K0 (Real.rpow_nonneg r0.le _)
    simp only [abs_mul]
    calc
      _≤(K*r^p)*(K*r^q)*(K*r^s)*(K*r^t) :=
        mul_le_mul (mul_le_mul (mul_le_mul A B (abs_nonneg _) (g p)) E (abs_nonneg _)
          (mul_nonneg (g p) (g q))) F (abs_nonneg _) (mul_nonneg (mul_nonneg (g p) (g q)) (g s))
      _=K^4*r^(p+q+s+t) := by simp only [Real.rpow_add r0]; ring
      _≤_ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le x1 gain) (by positivity)
  have W (i j : Ix3) :
      |d B*A x i j*V x i*V x j+B x*d (fun y=>A y i j)*V x i*V x j+
        B x*A x i j*d (fun y=>V y i)*V x j+B x*A x i j*V x i*d (fun y=>V y j)|≤4*C := by
    have A₁ := prod _ _ _ _ 1 0 (-(3/2)) (-(3/2)) (by norm_num) hbd (ha i j) (hv i) (hv j)
    have A₂ := prod _ _ _ _ 2 (-1) (-(3/2)) (-(3/2)) (by norm_num) hb (had i j) (hv i) (hv j)
    have A₃ := prod _ _ _ _ 2 0 (-(5/2)) (-(3/2)) (by norm_num) hb (ha i j) (hvd i) (hv j)
    have A₄ := prod _ _ _ _ 2 0 (-(3/2)) (-(5/2)) (by norm_num) hb (ha i j) (hv i) (hvd j)
    have H := (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add A₁ A₂)) A₃)) A₄)
    exact H.trans (by linarith)
  have Q (f : Ix3→ℝ) (G : ℝ) (h : ∀ j,|f j|≤G) : |∑ j : Ix3,f j|≤3*G := by
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun j _=>h j)).trans_eq (by simp))
  have R := actualOuter_same_pressure_quadratic_cartesian_derivative A B V x k bD aD vD
  change d (actualOuterSamePressureQuadratic A B V)=_ at R
  rw [R]
  exact (Q _ _ (fun i=>Q _ _ (W i))).trans (by dsimp only [C]; linarith)


theorem c30rTod5_the_same_original_pressure_defect_reads_its_true_small_value_and_radial_first_derivative_on_each_tail_point
    (γ:SpatialCov2)(l s:SpaceModel→ℝ)(V:SpaceModel→Ix3→ℝ)
    (x:SpaceModel)(K:ℝ)(K1:1≤K)(x1:1≤‖x‖)
    (ld:DifferentiableAt ℝ l x)(sd:DifferentiableAt ℝ s x)
    (aD:∀i j,DifferentiableAt ℝ (fun y=>(γ y)⁻¹ i j) x)
    (vD:∀i,DifferentiableAt ℝ (fun y=>V y i) x)
    (lB:|l x|≤K*‖x‖)(sB:|s x|≤K)
    (lj:∀i,|normCutSpatialPartial l x i|≤K)
    (sj:∀i,|normCutSpatialPartial s x i|≤K/‖x‖)
    (aB:∀i j,|((γ x)⁻¹) i j|≤K)
    (aj:∀i j k,|normCutSpatialPartial (fun y=>(γ y)⁻¹ i j) x k|≤K*‖x‖^(-1:ℝ))
    (vB:∀i,|V x i|≤K*‖x‖^(-(3/2):ℝ))
    (vj:∀i j,|normCutSpatialPartial (fun y=>V y i) x j|≤K*‖x‖^(-(5/2):ℝ)):
    let Q:=fun y=>(l y)^2*(s y)^2*((V y) ⬝ᵥ ((γ y)⁻¹ *ᵥ (V y)))
    let T:=4*K^4
    DifferentiableAt ℝ Q x ∧ |Q x|≤9*T^4/‖x‖ ∧
    ∀i,|normCutSpatialPartial Q x i|≤36*T^4/‖x‖^2:=by
  intro Q T
  let A:SpatialCov2:=fun y=>(γ y)⁻¹
  let B:SpaceModel→ℝ:=fun y=>(l y)^2*(s y)^2
  let r:=‖x‖
  have r0:0<r:=zero_lt_one.trans_le x1
  have K0:0≤K:=zero_le_one.trans K1
  have T0:0≤T:=by dsimp only [T];positivity
  have KT:K≤T:=by
    calc
      _ = K^1:=by ring
      _ ≤ K^4:=pow_le_pow_right₀ K1 (by norm_num)
      _ ≤ _:=by dsimp only [T];linarith only [pow_nonneg K0 4]
  have Bd:DifferentiableAt ℝ B x:=(ld.pow 2).mul (sd.pow 2)
  have data:Q=actualOuterSamePressureQuadratic A B V:=by
    funext y
    change (l y)^2*(s y)^2*(∑i:Ix3,V y i*(∑j:Ix3,A y i j*V y j))=
      ∑i:Ix3,∑j:Ix3,B y*A y i j*V y i*V y j
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [B]
    ring
  have b0:|B x|≤T*r^(2:ℝ):=by
    unfold B
    rw [abs_mul,abs_pow,abs_pow,Real.rpow_two]
    calc
      _ ≤ (K*r)^2*K^2:=mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) lB 2)
        (pow_le_pow_left₀ (abs_nonneg _) sB 2) (sq_nonneg _) (sq_nonneg _)
      _ ≤ T*r^2:=by dsimp only [T];nlinarith only [mul_nonneg (pow_nonneg K0 4) (sq_nonneg r)]
  have b1(i:Ix3):|normCutSpatialPartial B x i|≤T*r^(1:ℝ):=by
    let F:=fun y=>l y*s y
    have Fd:DifferentiableAt ℝ F x:=ld.mul sd
    have eq:B=(fun y=>(F y)^2):=funext (fun y=>by dsimp only [B,F];ring)
    have j:‖fderiv ℝ F x (endUnitAxis i)‖≤2*K^2:=by
      rw [Real.norm_eq_abs,show fderiv ℝ F x (endUnitAxis i)=
        normCutSpatialPartial l x i*s x+l x*normCutSpatialPartial s x i from
        actual_native_spin_scalar_axis_mul l s x i ld sd]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      have H:=mul_le_mul (lj i) sB (abs_nonneg _) K0
      have G:=mul_le_mul lB (sj i) (abs_nonneg _) (mul_nonneg K0 r0.le)
      have e:(K*r)*(K/‖x‖)=K^2:=by change (K*r)*(K/r)=_;field_simp [r0.ne'] <;> ring
      linarith only [H,G,e]
    have v:|F x|≤K^2*r:=by
      change |l x*s x|≤_
      rw [abs_mul]
      exact (mul_le_mul lB sB (abs_nonneg _) (mul_nonneg K0 r0.le)).trans_eq (by ring)
    have eF:normCutSpatialPartial B x i=2*F x*normCutSpatialPartial F x i:=by
      rw [eq]
      let L:=normCutLine x (endUnitAxis i)
      have hL:L 0=x:=by simp [L,normCutLine]
      have h:HasDerivAt (F ∘ L) (normCutSpatialPartial F x i) 0:=norm_cut_line_derivative _ Fd
      have h1:= h.pow 2
      have h2:HasDerivAt ((fun y=>(F y)^2) ∘ L)
          (normCutSpatialPartial (fun y=>(F y)^2) x i) 0:=
        norm_cut_line_derivative _ (Fd.pow 2)
      change HasDerivAt ((fun y=>(F y)^2) ∘ L) _ 0 at h1
      have a:=h2.unique h1
      simpa only [Function.comp_apply,hL,Nat.cast_ofNat,pow_one,show 2-1=1 by decide] using a
    rw [eF,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2),Real.rpow_one]
    have b:|normCutSpatialPartial F x i|≤2*K^2:=j
    exact (mul_le_mul (mul_le_mul_of_nonneg_left v (by norm_num)) b (abs_nonneg _) (by positivity)).trans_eq
      (by dsimp only [T];ring)
  have A0(i j:Ix3):|A x i j|≤T*r^(0:ℝ):=by rw [Real.rpow_zero,mul_one];exact (aB i j).trans KT
  have R0(i j k:Ix3):|normCutSpatialPartial (fun y=>A y i j) x k|≤T*r^(-1:ℝ):=
    (aj i j k).trans (mul_le_mul_of_nonneg_right KT (Real.rpow_nonneg r0.le _))
  have V0(i:Ix3):|V x i|≤T*r^(-(3/2):ℝ):=
    (vB i).trans (mul_le_mul_of_nonneg_right KT (Real.rpow_nonneg r0.le _))
  have V1(i j:Ix3):|normCutSpatialPartial (fun y=>V y i) x j|≤T*r^(-(5/2):ℝ):=
    (vj i j).trans (mul_le_mul_of_nonneg_right KT (Real.rpow_nonneg r0.le _))
  rw [data]
  let f:=fun i j y=>B y*A y i j*V y i*V y j
  have fD(i j:Ix3):DifferentiableAt ℝ (f i j) x:=((Bd.mul (aD i j)).mul (vD i)).mul (vD j)
  have row(i:Ix3):DifferentiableAt ℝ (fun y=>∑j:Ix3,f i j y) x:=by
    simp only [Fin.sum_univ_three]
    exact ((fD i 0).add (fD i 1)).add (fD i 2)
  have Qd:DifferentiableAt ℝ (actualOuterSamePressureQuadratic A B V) x:=by
    change DifferentiableAt ℝ (fun y=>∑i:Ix3,∑j:Ix3,f i j y) x
    let G:=fun i=>fun y=>∑j:Ix3,f i j y
    have e:(fun y=>∑i:Ix3,G i y)=((G 0+G 1)+G 2):=by
      funext y
      exact Fin.sum_univ_three (fun i=>G i y)
    change DifferentiableAt ℝ (fun y=>∑i:Ix3,G i y) x
    rw [e]
    exact ((row 0).add (row 1)).add (row 2)
  refine ⟨Qd,?_,fun i=>?_⟩
  · have absSum(h:Ix3→ℝ)(y:ℝ)(Q:∀i,|h i|≤y):|∑i:Ix3,h i|≤3*y:=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _=>Q i)).trans_eq (by simp))
    have h(i j:Ix3):|f i j x|≤T^4*r^(-1:ℝ):=by
      change |B x*A x i j*V x i*V x j|≤_
      simp only [abs_mul]
      calc
        _ ≤ (T*r^(2:ℝ))*(T*r^(0:ℝ))*(T*r^(-(3/2):ℝ))*(T*r^(-(3/2):ℝ)):=
          mul_le_mul (mul_le_mul (mul_le_mul b0 (A0 i j) (abs_nonneg _) (by positivity))
            (V0 i) (abs_nonneg _) (by positivity)) (V0 j) (abs_nonneg _) (by positivity)
        _ = _:=by rw [show (-1:ℝ)=2+0+ -(3/2)+ -(3/2) by ring]
                  simp only [Real.rpow_add r0];ring
    change |∑i:Ix3,∑j:Ix3,f i j x|≤_
    exact (absSum _ _ (fun i=>absSum _ _ (h i))).trans_eq (by
      rw [Real.rpow_neg r0.le,Real.rpow_one]; change _=9*T^4/r;ring)
  · have h:=c30rTod5_the_true_optical_quadratic_first_price_needs_only_one_inverse_derivative_radial_power
      A B V x i T T0 x1 Bd aD vD b0 (b1 i) A0 (fun i j=>R0 i j _) V0 (fun j=>V1 j i)
    refine h.trans_eq ?_
    rw [Real.rpow_neg r0.le,Real.rpow_two]
    rfl

#print axioms c30rTod5_the_true_optical_quadratic_first_price_needs_only_one_inverse_derivative_radial_power
#print axioms c30rTod5_the_same_original_pressure_defect_reads_its_true_small_value_and_radial_first_derivative_on_each_tail_point
end
end EMClassification.Tod4

