import integration_tod3.StationaryActualMixedMaxwell
import integration_tod3.StationaryActualKillingMetric
import integration_tod3.StationaryRicciVariation

/-! Actual conformal scalar trace in the gauge θ family. The
same Maxwell B=dζ contributes to dσ=i_T B and to its own
mixed divergence. Their exact cancellation gives Δσ=−(dy:B)/2. -/
namespace EMClassification.Tod3.StationaryRicci
open Filter Tod4
open scoped BigOperators Topology
noncomputable section

def writtenScalarCovector (σ : SpaceTimeModel→ℝ) (x : SpaceTimeModel) : Cov :=
  fun d=>chartPartial σ x d

def writtenScalarHessian (g : Cov2) (σ : SpaceTimeModel→ℝ) (x : SpaceTimeModel) : Cov₂ :=
  covDOne (writtenGamma g x) (writtenScalarCovector σ x)
    (fun d j=>chartPartial (fun u=>writtenScalarCovector σ u j) x d)

theorem actual_same_Maxwell_scalar_Laplacian
    (g B : Cov2) (σ : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (H : MetricConnectionAt g x)
    (hg : MetricJetAt g x) (hB : MetricJetAt B x)
    (hq : MetricJetAt (fun y=>(g y)⁻¹) x)
    (hinv : ∀ᶠ y in 𝓝 x,IsUnit (g y).det)
    (hsk : ∀ᶠ y in 𝓝 x,(B y).transpose= -B y)
    (hneg : ∀ᶠ y in 𝓝 x,(g y).det<0)
    (closeDual : ∀ i j k,exteriorDerivative (hodgeTwo g B) x i j k=0)
    (source : ∀ᶠ y in 𝓝 x,∀ j,chartPartial σ y j=B y 0 j) :
    let G := fun i j=>((g x)⁻¹) i j
    (∑ i,raise G (writtenScalarHessian g σ x i) i)=
      -(fullInner G (fun i j=>2*writtenStationaryGradY g x i j) (writtenMatrix B x))/2 := by
  let q := (g x)⁻¹
  let G : Cov₂ := fun i j=>q i j
  let Γ := writtenGamma g x
  let Y := writtenStationaryGradY g x
  let M := writtenMatrix B x
  let N := fun d=>chartLowerTwoNabla g B x d
  have hSymM : (g x).transpose=g x := by
    ext i j
    exact actual_writtenMetric_symm g x H j i
  have hqS : ∀ i j,G i j=G j i := by
    have hr : q.transpose=q := by
      unfold q
      rw [Matrix.transpose_nonsing_inv,hSymM]
    intro i j
    exact congrArg (fun R : Matrix I I ℝ=>R j i) hr
  have hskM : ∀ i j,M i j= -M j i := by
    intro i j
    exact congrArg (fun R : Matrix I I ℝ=>R j i) hsk.self_of_nhds
  have hN (i j : I) :
      writtenScalarHessian g σ x i j=N i 0 j+(∑ a,Γ a i 0*M a j) := by
    have h0 (k : I) : writtenScalarCovector σ x k=M 0 k := source.self_of_nhds k
    have eq : (fun u=>writtenScalarCovector σ u j)=ᶠ[𝓝 x] (fun u=>B u 0 j) :=
      source.mono (fun _ hu=>hu j)
    have he : chartPartial (fun u=>writtenScalarCovector σ u j) x i=
        chartPartial (fun u=>B u 0 j) x i := by
      unfold chartPartial
      rw [eq.fderiv_eq]
    unfold writtenScalarHessian covDOne
    simp only [he,h0,N,chartLowerTwoNabla,Matrix.sub_apply,Matrix.mul_apply,
      Matrix.transpose_apply,chartMatrixPartial,chartConnectionMatrix,norm_chartGamma_axes]
    have hcomm : (∑ k,Γ k i j*M 0 k)=(∑ k,B x 0 k*christoffel g x k i j) := by
      apply Finset.sum_congr rfl; intro k _
      exact mul_comm _ _
    change _ - (∑ k,Γ k i j*M 0 k) = _ - _ - _ + _
    rw [hcomm]
    unfold Γ M writtenGamma writtenMatrix
    ring
  have hZero : (∑ i,∑ j,G i j*N i 0 j)=0 := by
    have H0 := actual_mixed_current_from_Maxwell g B x H hg hB hq hinv hsk hneg closeDual 0
    simp only [actual_mixedForm_covDerivative g B x _ _ _ H hg hB hq hinv] at H0
    exact H0
  have R (i a : I) : Γ a i 0=raise G (Y i) a :=
    actual_writtenStationaryGradT_raises g x H hinv.self_of_nhds a i
  change (∑ i,raise G (writtenScalarHessian g σ x i) i)=
    -(fullInner G (fun i j=>2*Y i j) M)/2
  unfold raise
  simp only [hN,mul_add,Finset.sum_add_distrib,hZero,zero_add,R]
  change (∑ i,∑ j,G i j*(∑ a,raise G (Y i) a*M a j)) = _
  have hw : (∑ i,∑ j,G i j*(∑ a,raise G (Y i) a*M a j))=contractedGradKilling G Y M := by
    unfold contractedGradKilling
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hqS j i]
  rw [hw,actual_sigma_trace G Y M hqS hskM]

#print axioms actual_same_Maxwell_scalar_Laplacian
end
end EMClassification.Tod3.StationaryRicci

