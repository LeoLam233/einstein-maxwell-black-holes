import TOD4_GRAPH_ACTUAL_OUTER_SAME_ZETA_LOG_GRADIENT_R9

open Set Filter Function Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- The same cylindrical velocity norm, expanded in the real
Cartesian inverse orbit metric and the actual squared scale. -/
def actualOuterSamePressureQuadratic
    (A : SpatialCov2) (B : SpaceModel→ℝ) (V : SpaceModel→Ix3→ℝ) (x : SpaceModel) : ℝ :=
  ∑ i : Ix3,∑ j : Ix3,B x*A x i j*V x i*V x j

/-- A small actual norm is differentiated with the two true
velocity slots, the true inverse metric, and the true scale. -/
theorem actualOuter_same_pressure_quadratic_cartesian_derivative
    (A : SpatialCov2) (B : SpaceModel→ℝ) (V : SpaceModel→Ix3→ℝ)
    (x : SpaceModel) (k : Ix3)
    (bD : DifferentiableAt ℝ B x)
    (aD : ∀ i j,DifferentiableAt ℝ (fun y=>A y i j) x)
    (vD : ∀ i,DifferentiableAt ℝ (fun y=>V y i) x) :
    let d := fun f=>normCutSpatialPartial f x k
    d (actualOuterSamePressureQuadratic A B V)=
      ∑ i : Ix3,∑ j : Ix3,
      (d B*A x i j*V x i*V x j+B x*d (fun y=>A y i j)*V x i*V x j+
        B x*A x i j*d (fun y=>V y i)*V x j+B x*A x i j*V x i*d (fun y=>V y j)) := by
  intro d
  let F := fun i j y=>B y*A y i j*V y i*V y j
  have fD (i j : Ix3) : DifferentiableAt ℝ (F i j) x :=
    (((bD.mul (aD i j)).mul (vD i)).mul (vD j))
  have rows (i : Ix3) : DifferentiableAt ℝ (fun y=>∑ j : Ix3,F i j y) x :=
    (by
      simp only [Fin.sum_univ_three]
      change DifferentiableAt ℝ ((F i 0+F i 1)+F i 2) x
      exact ((fD i 0).add (fD i 1)).add (fD i 2))
  have all : d (actualOuterSamePressureQuadratic A B V)=∑ i : Ix3,∑ j : Ix3,d (F i j) := by
    change (fderiv ℝ (fun y=>∑ i : Ix3,∑ j : Ix3,F i j y) x) (endUnitAxis k)=_
    rw [fderiv_fun_sum (fun i _=>rows i),_root_.sum_apply]
    refine Finset.sum_congr rfl (fun i _=>?_ )
    rw [fderiv_fun_sum (fun j _=>fD i j),_root_.sum_apply]
    rfl
  rw [all]
  refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>?_))
  change (fderiv ℝ (F i j) x) (endUnitAxis k)=_
  rw [show fderiv ℝ (F i j) x=_ from (((bD.hasFDerivAt.mul (aD i j).hasFDerivAt).mul
    (vD i).hasFDerivAt).mul (vD j).hasFDerivAt).fderiv]
  simp only [d,normCutSpatialPartial,_root_.add_apply,_root_.smul_apply,smul_eq_mul,Pi.mul_apply]
  ring

/-- With the true annular graph first/second jets, the q derivative
has radial order −2 even before the improved Newton asymptotics. -/
theorem actualOuter_same_pressure_quadratic_first_jet_price
    (A : SpatialCov2) (B : SpaceModel→ℝ) (V : SpaceModel→Ix3→ℝ)
    (x : SpaceModel) (k : Ix3) (K : ℝ) (K0 : 0≤K) (x1 : 1≤‖x‖)
    (bD : DifferentiableAt ℝ B x)
    (aD : ∀ i j,DifferentiableAt ℝ (fun y=>A y i j) x)
    (vD : ∀ i,DifferentiableAt ℝ (fun y=>V y i) x) :
    let r := ‖x‖
    let d := fun f=>normCutSpatialPartial f x k
    |B x|≤K*r^(2:ℝ) → |d B|≤K*r^(1:ℝ) →
    (∀ i j,|A x i j|≤K*r^(0:ℝ)) →
    (∀ i j,|d (fun y=>A y i j)|≤K*r^(-3:ℝ)) →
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
    have A₂ := prod _ _ _ _ 2 (-3) (-(3/2)) (-(3/2)) (by norm_num) hb (had i j) (hv i) (hv j)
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

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_pressure_quadratic_cartesian_derivative
#print axioms EMClassification.Tod4.actualOuter_same_pressure_quadratic_first_jet_price