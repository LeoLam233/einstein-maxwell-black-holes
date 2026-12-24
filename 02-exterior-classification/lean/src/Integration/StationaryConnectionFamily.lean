import integration_tod3.StationaryMixedActualJet
import integration_tod3.StationaryActualConnectionDeriv
import integration_tod3.StationaryResidualTransport

/-! Actual Levi-Civita family variation from the jointly C²
metric and its actual inverse. The variation h and its spatial
jets are read from the same metric family, not chosen separately. -/
namespace EMClassification.Tod3.StationaryRicci
open Filter
open scoped Topology BigOperators
noncomputable section

def metricAnglePerturbation (g : ℝ→Cov2) (θ : ℝ) : Cov2 :=
  fun x i j=>angleTimeSlot (fun p=>g p.1 p.2 i j) θ x

def covariantProductionConnectionAngle (g : ℝ→Cov2) (θ : ℝ) (x : SpaceTimeModel) : Conn :=
  covariantLeviCivitaJet (fun i a=>((g θ x)⁻¹) i a)
    (fun i b c=>christoffel (g θ) x i b c) (fun i j=>metricAnglePerturbation g θ x i j)
    (fun d i j=>chartPartial (fun y=>metricAnglePerturbation g θ y i j) x d)

theorem actual_christoffel_has_covariant_angle_derivative
    (g : ℝ→Cov2) (θ : ℝ) (x : SpaceTimeModel)
    (hG : ∀ i j,ContDiffAt ℝ 2 (fun p : ℝ×SpaceTimeModel=>g p.1 p.2 i j) (θ,x))
    (hInv : ∀ i j,DifferentiableAt ℝ (fun t=>((g t x)⁻¹) i j) θ)
    (hG0 : IsUnit (g θ x).det)
    (hNondeg : ∀ᶠ t in 𝓝 θ,IsUnit (g t x).det)
    (hSymm : ∀ i j,metricAnglePerturbation g θ x i j=metricAnglePerturbation g θ x j i)
    (hTor : ∀ u i j,christoffel (g θ) x u i j=christoffel (g θ) x u j i)
    (i b c : I) :
    HasDerivAt (fun t=>christoffel (g t) x i b c)
       (covariantProductionConnectionAngle g θ x i b c) θ := by
  let dG := metricAnglePerturbation g θ x
  let inv (t : ℝ) : Matrix Ix4 Ix4 ℝ := (g t x)⁻¹
  let dInv : Matrix Ix4 Ix4 ℝ := fun i j=>deriv (fun t=>inv t i j) θ
  have dR : StationaryTransform.MatrixAngleDeriv (fun t=>g t x) dG θ := by
    intro a k
    have hh : DifferentiableAt ℝ (fun p : ℝ×SpaceTimeModel=>g p.1 p.2 a k) (θ,x) :=
      (hG a k).differentiableAt (by decide)
    have hP := (hasFDerivAt_id (𝕜:=ℝ) θ).prodMk (hasFDerivAt_const (𝕜:=ℝ) x θ)
    have ht : DifferentiableAt ℝ (fun t=>g t x a k) θ :=
      (HasFDerivAt.comp (f:=fun t=>(t,x)) (g:=fun p : ℝ×SpaceTimeModel=>g p.1 p.2 a k)
        θ hh.hasFDerivAt hP).differentiableAt
    exact ht.hasDerivAt
  have hI : StationaryTransform.MatrixAngleDeriv inv dInv θ :=
    fun i j=>(hInv i j).hasDerivAt
  have invLeft : inv θ * g θ x=1 := Matrix.nonsing_inv_mul _ hG0
  have evInv : ∀ᶠ t in 𝓝 θ,g t x*inv t=1 :=
    hNondeg.mono (fun t ht=>Matrix.mul_nonsing_inv _ ht)
  have invRead := StationaryTransform.actual_inverse_angle_from_actual_product
    (fun t=>g t x) inv dG dInv θ dR hI invLeft evInv
  have dJ (d a b : I) :=
    actual_mixed_chart_angle_derivative (fun p : ℝ×SpaceTimeModel=>g p.1 p.2 a b) θ x d (hG a b)
  have hv := actual_leviCivita_connection_derivative g x θ
    (fun i a=>dInv i a) (fun d a b=>chartPartial (fun y=>metricAnglePerturbation g θ y a b) x d)
    hI dJ i b c
  have invJet : ∀ i a,dInv i a=
      -(∑ k,∑ u,inv θ i k*dG k u*inv θ u a) := by
    intro i a
    rw [invRead]
    simp only [Matrix.neg_apply,Matrix.mul_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
  have Gread (i b c : I) :
      christoffel (g θ) x i b c =
        ∑ a,inv θ i a*lowerLinearLeviCivita (fun d p q=>chartPartial (fun y=>g θ y p q) x d) a b c := by
    unfold christoffel lowerLinearLeviCivita inv
    rw [←tod_sum_div]
    apply Finset.sum_congr rfl; intro a _
    ring
  have ht := actual_inverse_LeviCivita_contraction (fun i a=>inv θ i a) (fun i a=>dInv i a)
    (fun i a=>dG i a) (fun d p q=>chartPartial (fun y=>g θ y p q) x d)
    (fun d p q=>chartPartial (fun y=>metricAnglePerturbation g θ y p q) x d)
    (fun i b c=>christoffel (g θ) x i b c) i b c hTor hSymm invJet Gread
  change HasDerivAt _ (∑ a,(dInv i a*lowerLinearLeviCivita
        (fun d p q=>chartPartial (fun y=>g θ y p q) x d) a b c+
      inv θ i a*lowerLinearLeviCivita
        (fun d p q=>chartPartial (fun y=>metricAnglePerturbation g θ y p q) x d) a b c)) θ at hv
  rw [ht] at hv
  exact hv

#print axioms actual_christoffel_has_covariant_angle_derivative
end
end EMClassification.Tod3.StationaryRicci

