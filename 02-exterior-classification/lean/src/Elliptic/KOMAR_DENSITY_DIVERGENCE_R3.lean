import TOD4_KOMAR_EPSILON_DIVERGENCE_R5
import TOD4_CORRECTED_KILLING_FORMS_R2
import NULL_AREA_ACTUAL_WEIGHTED_DIVERGENCE_R3

/-! Komar bridge for the actual coordinate Hodge and actual metric
volume: d* is minus the Hodge contraction of the real raised
divergence. This shares the original classification density/Γ theorem. -/
namespace EMClassification.Tod4
open Filter Set
open scoped BigOperators Topology
noncomputable section

def densityRaisedTwo (g B : Cov2) : Cov2 :=
  fun y a b => chartVolumeDensity g y * raiseTwo g B y a b

def starFromDensity (Q : Cov2) : Cov2 :=
  fun y i j => (1/2) * ∑ a : Ix4, ∑ b : Ix4, leviCivita i j a b * Q y a b

theorem hodgeTwo_as_density (g B : Cov2) (x : SpaceTimeModel)
    (h : (g x).det < 0) (i j : Ix4) :
    hodgeTwo g B x i j = starFromDensity (densityRaisedTwo g B) x i j := by
  unfold hodgeTwo starFromDensity densityRaisedTwo chartVolumeDensity
  rw [abs_of_neg h]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem chartPartial_sum_fin4 (A : Ix4 → SpaceTimeModel → ℝ)
    (x : SpaceTimeModel) (i : Ix4)
    (hA : ∀ a, DifferentiableAt ℝ (A a) x) :
    chartPartial (fun y => ∑ a : Ix4, A a y) x i =
      ∑ a : Ix4, chartPartial (A a) x i := by
  unfold chartPartial
  simpa only [sum_apply] using congrArg (fun D : SpaceTimeModel →L[ℝ] ℝ => D (eAxis i))
    (fderiv_fun_sum (u:=(Finset.univ : Finset Ix4)) (fun a _ => hA a))

private theorem chartPartial_multiply_const (c : ℝ) (A : SpaceTimeModel → ℝ)
    (x : SpaceTimeModel) (i : Ix4) (hA : DifferentiableAt ℝ A x) :
    chartPartial (fun y => c * A y) x i = c * chartPartial A x i := by
  rw [chartPartial_product (fun _ => c) A x i (differentiableAt_const c) hA]
  simp [chartPartial]

theorem chartPartial_starFromDensity (Q : Cov2) (x : SpaceTimeModel) (i j k : Ix4)
    (hQ : ∀ a b, DifferentiableAt ℝ (fun y => Q y a b) x) :
    chartPartial (fun y => starFromDensity Q y j k) x i =
      (1/2) * ∑ a : Ix4, ∑ b : Ix4, leviCivita j k a b * chartPartial (fun y => Q y a b) x i := by
  let A (a b : Ix4) := fun y => leviCivita j k a b * Q y a b
  have ha (a b : Ix4) : DifferentiableAt ℝ (A a b) x := (hQ a b).const_mul _
  have hs (a : Ix4) : DifferentiableAt ℝ (fun y => ∑ b : Ix4, A a b y) x :=
    DifferentiableAt.fun_sum (fun b _ => ha a b)
  have hss : DifferentiableAt ℝ (fun y => ∑ a : Ix4, ∑ b : Ix4, A a b y) x :=
    DifferentiableAt.fun_sum (fun a _ => hs a)
  change chartPartial (fun y => (1/2) * ∑ a : Ix4, ∑ b : Ix4, A a b y) x i = _
  rw [chartPartial_multiply_const _ _ _ _ hss, chartPartial_sum_fin4 _ _ _ hs]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [chartPartial_sum_fin4 _ _ _ (ha a)]
  apply Finset.sum_congr rfl
  intro b _
  exact chartPartial_multiply_const (leviCivita j k a b) (fun y => Q y a b) x i (hQ a b)

def raisedColumn (g B : Cov2) (c : Ix4) (y : SpaceTimeModel) : SpaceTimeModel :=
  WithLp.toLp 2 (fun a : Ix4 => raiseTwo g B y a c)

theorem komar_chart_dstar_weighted
    (g B : Cov2) (x : SpaceTimeModel) (i j k : Ix4)
    (hG : MetricJetAt g x) (hsym : (g x).transpose = g x)
    (hx : (g x).det < 0)
    (hneg : ∀ᶠ y in 𝓝 x, (g y).det < 0)
    (hRaise : ∀ a b, DifferentiableAt ℝ (fun y => raiseTwo g B y a b) x)
    (hSkew : ∀ᶠ y in 𝓝 x, ∀ a b, raiseTwo g B y a b = -raiseTwo g B y b a) :
    exteriorDerivative (hodgeTwo g B) x i j k =
      -(∑ c : Ix4, leviCivita c i j k *
        (chartVolumeDensity g x * chartVectorDivergence g (raisedColumn g B c) x)) := by
  let Q := densityRaisedTwo g B
  let D : Ix4 → Ix4 → Ix4 → ℝ :=
    fun a b c => chartPartial (fun y => Q y b c) x a
  have hQ (a b : Ix4) : DifferentiableAt ℝ (fun y => Q y a b) x :=
    (chartVolume_differentiable g x hG hx).mul (hRaise a b)
  have hDs (a b c : Ix4) : D a b c = -D a c b := by
    have he : (fun y => Q y b c) =ᶠ[𝓝 x] fun y => -Q y c b := by
      filter_upwards [hSkew] with y hy
      change chartVolumeDensity g y * raiseTwo g B y b c =
        -(chartVolumeDensity g y * raiseTwo g B y c b)
      rw [hy b c, mul_neg]
    change chartPartial (fun y => Q y b c) x a = -chartPartial (fun y => Q y c b) x a
    unfold chartPartial
    rw [he.fderiv_eq, fderiv_fun_neg, neg_apply]
  have hp (a b c : Ix4) : chartPartial (fun y => hodgeTwo g B y b c) x a =
      chartPartial (fun y => starFromDensity Q y b c) x a := by
    have he : (fun y => hodgeTwo g B y b c) =ᶠ[𝓝 x] fun y => starFromDensity Q y b c :=
      hneg.mono (fun y hy => hodgeTwo_as_density g B y hy b c)
    exact congrArg (fun L : SpaceTimeModel →L[ℝ] ℝ => L (eAxis a)) he.fderiv_eq
  have hF (c : Ix4) : (∑ a : Ix4, D a a c) =
      chartVolumeDensity g x * chartVectorDivergence g (raisedColumn g B c) x :=
    chartVolume_weighted_actual g (raisedColumn g B c) x hG hsym hx (fun a => hRaise a c)
  unfold exteriorDerivative
  rw [hp i j k, hp j k i, hp k i j, chartPartial_starFromDensity _ _ _ _ _ hQ,
    chartPartial_starFromDensity _ _ _ _ _ hQ, chartPartial_starFromDensity _ _ _ _ _ hQ]
  calc
    _ = (1/2) * ((∑ a : Ix4, ∑ b : Ix4, leviCivita j k a b * D i a b) +
        (∑ a : Ix4, ∑ b : Ix4, leviCivita k i a b * D j a b) +
        (∑ a : Ix4, ∑ b : Ix4, leviCivita i j a b * D k a b)) := by
          unfold D
          ring
    _ = _ := by rw [komar_epsilon_divergence D hDs i j k]; simp only [hF]

def komarStarRicci (g : Cov2) (T : SpaceTimeModel → SpaceTimeModel)
    (x : SpaceTimeModel) (i j k : Ix4) : ℝ :=
  chartVolumeDensity g x * ∑ a : Ix4, leviCivita a i j k *
    ∑ b : Ix4, ((g x)⁻¹) a b * (∑ d : Ix4, T x d * ricci g x d b)

/-- The exact +2 in C30R follows from the physical -2 in the raised
Killing divergence and the four-dimensional Hodge divergence sign.
No independent choice of signs is made for individual horizon ends. -/
theorem komar_dstar_from_sameRicci
    (g B : Cov2) (T : SpaceTimeModel → SpaceTimeModel)
    (x : SpaceTimeModel) (i j k : Ix4)
    (hG : MetricJetAt g x) (hsym : (g x).transpose = g x)
    (hx : (g x).det < 0)
    (hneg : ∀ᶠ y in 𝓝 x, (g y).det < 0)
    (hRaise : ∀ a b, DifferentiableAt ℝ (fun y => raiseTwo g B y a b) x)
    (hSkew : ∀ᶠ y in 𝓝 x, ∀ a b, raiseTwo g B y a b = -raiseTwo g B y b a)
    (hdiv : ∀ a : Ix4, chartVectorDivergence g (raisedColumn g B a) x =
      -2 * ∑ b : Ix4, ((g x)⁻¹) a b * (∑ d : Ix4, T x d * ricci g x d b)) :
    exteriorDerivative (hodgeTwo g B) x i j k = 2 * komarStarRicci g T x i j k := by
  rw [komar_chart_dstar_weighted g B x i j k hG hsym hx hneg hRaise hSkew]
  simp only [hdiv,komarStarRicci,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro d _
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.hodgeTwo_as_density
#print axioms EMClassification.Tod4.chartPartial_starFromDensity
#print axioms EMClassification.Tod4.komar_chart_dstar_weighted

#print axioms EMClassification.Tod4.komar_dstar_from_sameRicci
