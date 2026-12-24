import integration_tod3.RestActualSamePhysicalAnnularInterior

/-! A reusable same-scale bound for the actual finite augmented fields.
No differentiability or PDE norm is estimated by a different solution. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 SpinClifford
open scoped Topology BigOperators ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

abbrev RestFiniteJet (I : Type*) := Ix3 × I

def restFiniteValue {I : Type*} (u : I→SpaceModel→ℝ) (x : SpaceModel) : I→ℝ :=
  fun i=>u i x

structure RestFiniteLocalCoefficientBudget {I : Type*} [Fintype I]
    (A : (I→ℝ)→Matrix Ix3 Ix3 ℝ)
    (C : (I→ℝ)→I→RestFiniteJet I→RestFiniteJet I→ℝ) (δ K : ℝ) : Prop where
  ellipticity : ∀ v∈closedBall (0 : I→ℝ) δ,∀ y : SpaceModel,
    (1/2)*‖y‖^2 ≤ spinPhysicalQuadratic (A v) (fun i=>y i)
  aMagnitude : ∀ v∈closedBall (0 : I→ℝ) δ,∀ i j,|A v i j|≤K
  aIncrement : ∀ v∈closedBall (0 : I→ℝ) δ,∀ w∈closedBall (0 : I→ℝ) δ,
    ∀ i j,|A v i j-A w i j|≤K*‖v-w‖
  cMagnitude : ∀ v∈closedBall (0 : I→ℝ) δ,∀ i p q,|C v i p q|≤K
  cIncrement : ∀ v∈closedBall (0 : I→ℝ) δ,∀ w∈closedBall (0 : I→ℝ) δ,
    ∀ i p q,|C v i p q-C w i p q|≤K*‖v-w‖

theorem rest_actual_finite_annular_value_local
    {I : Type*} [Fintype I] (u : I→SpaceModel→ℝ) (x : SpaceModel) (M δ : ℝ)
    (M0 : 0≤M) (Mδ : M≤δ) (hu : ∀ i,|u i x|≤M) :
    restFiniteValue u x∈closedBall (0 : I→ℝ) δ := by
  have E : ‖restFiniteValue u x‖≤M := by
    apply (pi_norm_le_iff_of_nonneg M0).mpr
    intro i
    exact (Real.norm_eq_abs (u i x)).symm ▸ hu i
  exact mem_closedBall.mpr (by rw [dist_zero_right]; exact E.trans Mδ)

theorem rest_actual_finite_annular_Value_difference
    {I : Type*} [Fintype I] (u : I→SpaceModel→ℝ) (z : SpaceModel)
    (C : ∀ i,ContDiffOn ℝ 2 (u i) (ball z 2))
    (M : ℝ) (M0 : 0≤M)
    (hM : ∀ i x,x∈ball z 1→∀ a : Ix3,|graphDir (endUnitAxis a) (u i) x|≤M)
    (x y : SpaceModel) (hx : x∈ball z 1) (hy : y∈ball z 1) :
    (∀ i,|u i x-u i y|≤3*M*‖x-y‖) ∧
      ‖restFiniteValue u x-restFiniteValue u y‖≤3*M*‖x-y‖ := by
  have H (i : I) := rest_actual_cartesian_values_Lipschitz (u i)
    (ball z 1) (convex_ball _ _) (fun t ht=>by
      have ht2 := ball_subset_ball (by norm_num : (1:ℝ)≤2) ht
      exact ((C i t ht2).contDiffAt (isOpen_ball.mem_nhds ht2)).differentiableAt (by norm_num))
    M M0 (fun t ht=>hM i t ht) x y hx hy
  refine ⟨H,?_⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  simpa only [Pi.sub_apply,restFiniteValue,Real.norm_eq_abs] using H k

theorem rest_actual_normalized_annular_Hessian_finite_native
    {I : Type*} [Fintype I] (A0 : (I→ℝ)→Matrix Ix3 Ix3 ℝ)
    (C : (I→ℝ)→I→RestFiniteJet I→RestFiniteJet I→ℝ)
    (α δ K : ℝ) (α0 : 0<α) (α1 : α<1) (δ0 : 0<δ) (K1 : 1≤K)
    (P : RestFiniteLocalCoefficientBudget A0 C δ K) :
    ∃ M₀>0,∃ C₀≥0,
    ∀ (z : SpaceModel) (u : I→SpaceModel→ℝ) (M : ℝ),0≤M→M≤M₀→
      (∀ i,ContDiffOn ℝ 2 (u i) (ball z 2)) →
      (∀ x∈ball z 1,∀ a b,A0 (restFiniteValue u x) a b=A0 (restFiniteValue u x) b a) →
      (∀ i x,x∈ball z 1→|u i x|≤M) →
      (∀ i x,x∈ball z 1→∀ a : Ix3,|graphDir (endUnitAxis a) (u i) x|≤M) →
      (∀ i x,x∈ball z 1→actualNewtonMatrixContraction (fun v=>A0 (restFiniteValue u v))
        (graphCoreHessian (u i)) x=
        ∑ j : RestFiniteJet I,∑ k : RestFiniteJet I,C (restFiniteValue u x) i j k*
          graphDir (endUnitAxis j.1) (u j.2) x*graphDir (endUnitAxis k.1) (u k.2) x) →
      ∀ x∈ball z (1/2),restCombinedFieldHessianSize u x≤C₀*M := by
  have K0 : 0≤K := zero_le_one.trans K1
  let N : ℝ := Fintype.card (RestFiniteJet I)
  let B := 6*K
  let cS := 8*N^2*(3*K)
  have B0 : 0≤B := by unfold B; positivity
  have cS0 : 0≤cS := by unfold cS; positivity
  obtain ⟨C₀,C₀0,μ,μ0,absorb⟩ := rest_actual_annular_Hessian_small_absorption
    (I:=I) α (1/2) B 3 cS α0 α1 (by norm_num) B0 (by norm_num) cS0
  let M₀ := min μ (min δ 1)
  have M₀0 : 0<M₀ := lt_min μ0 (lt_min δ0 zero_lt_one)
  refine ⟨M₀,M₀0,C₀,C₀0,?_⟩
  intro z u M M0 MM₀ hC hSym h0 h1 hEq
  have Mδ : M≤δ := MM₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have M1 : M≤1 := MM₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  let G := restFiniteValue u
  let A := fun v=>A0 (G v)
  let f := fun i x=>∑ j : RestFiniteJet I,∑ k : RestFiniteJet I,C (G x) i j k*
    graphDir (endUnitAxis j.1) (u j.2) x*graphDir (endUnitAxis k.1) (u k.2) x
  have Gsmall (x : SpaceModel) (hx : x∈ball z 1) : G x∈closedBall 0 δ :=
    rest_actual_finite_annular_value_local u x M δ M0 Mδ (fun i=>h0 i x hx)
  have rho0 (x : SpaceModel) (hx : x∈ball z 1) : 0≤restAnnularQuarterRadius z x := by
    unfold restAnnularQuarterRadius restAnnularBoundaryDistance
    exact div_nonneg (sub_nonneg.mpr (mem_ball.mp hx).le) (by norm_num)
  have rho1 (x : SpaceModel) : restAnnularQuarterRadius z x≤1 := by
    unfold restAnnularQuarterRadius restAnnularBoundaryDistance
    linarith only [(dist_nonneg : 0≤dist x z)]
  have onChart (x : SpaceModel) (hx : x∈ball z 1) (y : SpaceModel) (hy : y∈ball (0:SpaceModel) 1) :
      restScaledAnnularMap x (restAnnularQuarterRadius z x) y∈ball z 1 :=
    (rest_actual_annular_inner_ball_distance z x _
      hx (rest_actual_annular_quarter_subscale z x y hx hy)).1
  have chartDiff (x : SpaceModel) (hx : x∈ball z 1) (y y' : SpaceModel)
      (hy : y∈ball (0:SpaceModel) 1) (hy' : y'∈ball (0:SpaceModel) 1) :
      let ρ := restAnnularQuarterRadius z x
      let φ := restScaledAnnularMap x ρ
      ‖G (φ y)-G (φ y')‖≤3*M*(ρ*‖y-y'‖) := by
    dsimp only
    have H := (rest_actual_finite_annular_Value_difference u z hC M M0 h1 _ _
      (onChart x hx y hy) (onChart x hx y' hy')).2
    rwa [rest_actual_annular_rescaled_distance x y y' _ (rho0 x hx)] at H
  refine absorb z u f A M M0 (MM₀.trans (min_le_left _ _)) hC hSym
    (fun y hy v=>P.ellipticity (G y) (Gsmall y hy) v) hEq ?_ ?_ ?_
  · intro x hx a b
    let ρ := restAnnularQuarterRadius z x
    let φ := restScaledAnnularMap x ρ
    constructor
    · intro y hy
      exact (P.aMagnitude (G (φ y)) (Gsmall _ (onChart x hx y hy)) a b).trans (by unfold B; linarith)
    · intro y hy y' hy'
      have H := P.aIncrement (G (φ y)) (Gsmall _ (onChart x hx y hy))
        (G (φ y')) (Gsmall _ (onChart x hx y' hy')) a b
      refine (H.trans (mul_le_mul_of_nonneg_left (chartDiff x hx y y' hy hy') K0)).trans ?_
      have Q := rest_unit_ball_distance_holder 0 y y' hy hy' α α0.le α1.le
      have E : M*ρ≤1 := (mul_le_mul M1 (rho1 x) (rho0 x hx) zero_le_one).trans_eq (one_mul 1)
      have F := mul_le_mul_of_nonneg_right E (by positivity : 0≤3*K*‖y-y'‖)
      have J := mul_le_mul_of_nonneg_left Q (by positivity : 0≤3*K)
      change K*(3*M*(ρ*‖y-y'‖))≤B*‖y-y'‖^α
      unfold B
      linarith only [F,J]
  · intro x hx i y hy
    let ρ := restAnnularQuarterRadius z x
    let φ := restScaledAnnularMap x ρ
    have H := (rest_actual_finite_annular_Value_difference u z hC M M0 h1
      (φ y) x (onChart x hx y hy) hx).1 i
    have J : ‖φ y-x‖=ρ*‖y‖ := by
      change ‖x+ρ • y-x‖=_
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (rho0 x hx)]
    rw [J] at H
    have J' : ‖y‖≤1 := (by simpa only [dist_zero_right] using mem_ball.mp hy : ‖y‖<1).le
    refine H.trans ?_
    have Q := mul_le_mul_of_nonneg_left J' (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤3) M0)
      (rho0 x hx))
    change 3*M*(ρ*‖y‖)≤ρ*3*M
    linarith only [Q]
  · intro S S0 hS x hx i
    let ρ := restAnnularQuarterRadius z x
    let φ := restScaledAnnularMap x ρ
    let c (a b : RestFiniteJet I) (y : SpaceModel) := C (G (φ y)) i a b
    let j (a : RestFiniteJet I) (y : SpaceModel) := graphDir (endUnitAxis a.1) (u a.2) (φ y)
    have aS (a b : RestFiniteJet I) (y : SpaceModel) (hy : y∈ball 0 1) :
        |c a b y|≤3*K :=
      (P.cMagnitude (G (φ y)) (Gsmall _ (onChart x hx y hy)) i a b).trans (by linarith)
    have aD (a b : RestFiniteJet I) (y y' : SpaceModel) (hy : y∈ball 0 1) (hy' : y'∈ball 0 1) :
        |c a b y-c a b y'|≤3*K*M*‖y-y'‖ := by
      have H := P.cIncrement (G (φ y)) (Gsmall _ (onChart x hx y hy))
        (G (φ y')) (Gsmall _ (onChart x hx y' hy')) i a b
      refine (H.trans (mul_le_mul_of_nonneg_left (chartDiff x hx y y' hy hy') K0)).trans ?_
      have E := mul_le_mul_of_nonneg_right (rho1 x) (by positivity : 0≤3*K*M*‖y-y'‖)
      change K*(3*M*(ρ*‖y-y'‖))≤_
      linarith only [E]
    have jS (a : RestFiniteJet I) (y : SpaceModel) (hy : y∈ball 0 1) :
        |j a y|≤M := h1 a.2 _ (onChart x hx y hy) a.1
    have jD (a : RestFiniteJet I) (y y' : SpaceModel) (hy : y∈ball 0 1) (hy' : y'∈ball 0 1) :
        |j a y-j a y'|≤2*S*‖y-y'‖ :=
      rest_actual_annular_jet_Lipschitz_at_quarter_scale u z hC S S0 hS x hx a.2 a.1 y y' hy hy'
    have H := rest_actual_normalized_quadratic_source_Holder 0 α ρ (3*K) M (2*S)
      α0.le α1.le (by positivity) M0 M1 (by positivity) c j aS aD jS jD
    have W : 4*ρ^2*N^2*(3*K)*M*(M+2*S)≤ρ^2*cS*M*(M+S) := by
      have E := mul_nonneg (by positivity : 0≤4*ρ^2*N^2*(3*K)*M) M0
      unfold cS
      linarith only [E]
    constructor
    · intro y hy
      exact (H.1 y hy).trans W
    · intro y hy y' hy'
      exact (H.2 y hy y' hy').trans (mul_le_mul_of_nonneg_right W (Real.rpow_nonneg (norm_nonneg _) _))


#print axioms rest_actual_finite_annular_value_local
#print axioms rest_actual_finite_annular_Value_difference
#print axioms rest_actual_normalized_annular_Hessian_finite_native
end
end EMClassification.Tod3.RestHarmonic
