import integration_tod3.StationaryActualKillingMetric
import integration_tod3.StationaryActualRankConnectionGerm
import integration_tod3.StationaryConformalNabla
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Actual chart data for the conformal connection. The scalar
gradient is raised with the genuine inverse metric before
differentiation; the Christoffel compatibility uses that same g. -/
namespace EMClassification.Tod3.StationaryRicci
open Filter Tod4
open scoped BigOperators Topology ContDiff
noncomputable section

def scalarOne (σ : SpaceTimeModel→ℝ) (u : SpaceTimeModel) : Cov := fun i=>chartPartial σ u i
def scalarGradRaised (g : Cov2) (σ : SpaceTimeModel→ℝ) (u : SpaceTimeModel) : Cov :=
  ((g u)⁻¹).mulVec (scalarOne σ u)

theorem actual_partial_fun_sum
    (f : I→SpaceTimeModel→ℝ) (x : SpaceTimeModel) (d : I)
    (hf : ∀ i,DifferentiableAt ℝ (f i) x) :
    chartPartial (fun u=>∑ i,f i u) x d=∑ i,chartPartial (f i) x d := by
  unfold chartPartial
  simpa only [sum_apply] using congrArg (fun F : SpaceTimeModel→L[ℝ] ℝ=>F (eAxis d))
    (fderiv_fun_sum (u:=(Finset.univ : Finset I)) (fun i _=>hf i))

theorem actual_partial_scalarOne
    (σ : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (hσ : ContDiffAt ℝ 2 σ x) (_d i : I) :
    HasFDerivAt (fun u=>scalarOne σ u i)
      ((ContinuousLinearMap.apply ℝ ℝ (eAxis i)).comp (fderiv ℝ (fderiv ℝ σ) x)) x := by
  have hD := (hσ.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ (eAxis i)).hasFDerivAt.comp _ hD.hasFDerivAt

theorem actual_scalar_covHessian_symmetric
    (g : Cov2) (σ : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (hσ : ContDiffAt ℝ 2 σ x)
    (h : MetricConnectionAt g x) (b c : I) :
    covDOne (writtenGamma g x) (scalarOne σ x) (chartOnePartial (scalarOne σ) x) b c=
      covDOne (writtenGamma g x) (scalarOne σ x) (chartOnePartial (scalarOne σ) x) c b := by
  unfold covDOne chartOnePartial chartPartial
  rw [(actual_partial_scalarOne σ x hσ b c).fderiv,(actual_partial_scalarOne σ x hσ c b).fderiv]
  have he := (hσ.isSymmSndFDerivAt (by simp)) (eAxis b) (eAxis c)
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,he,
    actual_writtenGamma_torsion g x h _ c b]

theorem actual_raise_scalar_gradient_derivative
    (g : Cov2) (σ : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (hσ : ContDiffAt ℝ 2 σ x) (h : MetricConnectionAt g x)
    (hg : MetricJetAt g x) (hq : MetricJetAt (fun y=>(g y)⁻¹) x)
    (hinv : ∀ᶠ y in 𝓝 x,IsUnit (g y).det) (d a : I) :
    covDContravector (writtenGamma g x) (scalarGradRaised g σ x)
      (chartOnePartial (scalarGradRaised g σ) x) d a=
      raise (fun i j=>((g x)⁻¹) i j) (covDOne (writtenGamma g x) (scalarOne σ x)
        (chartOnePartial (scalarOne σ) x) d) a := by
  let Q : Cov2 := fun u=>(g u)⁻¹
  let q := Q x
  let v := scalarOne σ x
  let A := chartConnectionMatrix g x d
  let dv : Cov := fun i=>chartPartial (fun u=>scalarOne σ u i) x d
  have p (b : I) : chartOnePartial (scalarGradRaised g σ) x d b=
      ((chartMatrixPartial Q x d).mulVec v+q.mulVec dv) b := by
    change chartPartial (fun u=>∑ i,Q u b i*scalarOne σ u i) x d=_
    have F := actual_partial_fun_sum (fun i u=>Q u b i*scalarOne σ u i) x d
      (fun i=>(hq b i).mul (actual_partial_scalarOne σ x hσ d i).differentiableAt)
    rw [F]
    have h0 (i : I) := actual_written_partial_mul (fun u=>Q u b i) (fun u=>scalarOne σ u i) x d
      (hq b i) (actual_partial_scalarOne σ x hσ d i).differentiableAt
    simp only [h0,Finset.sum_add_distrib,Pi.add_apply,Matrix.mulVec,dotProduct,chartMatrixPartial,dv,v,q]
  have pq : chartMatrixPartial Q x d= -(A*q+q*A.transpose) :=
    trueInverseMetricPartial_reads_connection g x d h hg hq hinv
  unfold covDContravector
  rw [p,pq]
  have E (b : I) : (∑ k,writtenGamma g x b d k*scalarGradRaised g σ x k) =
      A.mulVec (q.mulVec v) b := by
    simp only [A,v,q,Matrix.mulVec,dotProduct,chartConnectionMatrix,norm_chartGamma_axes]
    rfl
  rw [E]
  have C (b : I) : covDOne (writtenGamma g x) v (chartOnePartial (scalarOne σ) x) d b=
      (dv-A.transpose.mulVec v) b := by
    unfold covDOne
    simp only [dv,chartOnePartial,Pi.sub_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
      A,chartConnectionMatrix,norm_chartGamma_axes,writtenGamma]
  change ((-(A*q+q*A.transpose)).mulVec v+q.mulVec dv) a+A.mulVec (q.mulVec v) a =
    (q.mulVec (covDOne (writtenGamma g x) v (chartOnePartial (scalarOne σ) x) d)) a
  rw [show covDOne (writtenGamma g x) v (chartOnePartial (scalarOne σ) x) d=dv-A.transpose.mulVec v from funext C]
  simp only [Matrix.neg_mulVec,Matrix.add_mulVec,Matrix.mulVec_sub,←Matrix.mulVec_mulVec,
    Pi.neg_apply,Pi.add_apply,Pi.sub_apply]
  ring

theorem actual_conformalConnection_kronecker
    (g : Cov2) (x : SpaceTimeModel) (hinv : IsUnit (g x).det) (v : Cov) (a b c : I) :
    conformalConnectionSlot (fun i j=>((g x)⁻¹) i j) (writtenMatrix g x) v a b c=
      conformalDeltaSlot (fun i j=>((g x)⁻¹) i j) (writtenMatrix g x) v a b c := by
  let q := (g x)⁻¹
  have Inv (k : I) : (∑ i,q a i*g x i k)=(if a=k then 1 else 0) := by
    simpa only [Matrix.mul_apply,Matrix.one_apply] using
      congrArg (fun Q : Matrix I I ℝ=>Q a k) (Matrix.nonsing_inv_mul (g x) hinv)
  have entry (i : I) : q a i*(v b*g x i c+v c*g x i b-v i*g x b c)=
      (q a i*g x i c)*v b+(q a i*g x i b)*v c-g x b c*(q a i*v i) := by ring
  unfold conformalConnectionSlot
  rw [tod_sum_div]
  change (∑ i,q a i*(v b*g x i c+v c*g x i b-v i*g x b c))/2=_
  unfold conformalDeltaSlot writtenMatrix raise
  simp only [entry,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum,Inv]
  by_cases ab : a=b <;> by_cases ac : a=c <;> simp [ab,ac,Finset.mul_sum] <;> ring

theorem actual_conformalConnection_trace_kronecker
    (g : Cov2) (x : SpaceTimeModel) (H : MetricConnectionAt g x)
    (hInv : IsUnit (g x).det) (v : Cov) (c : I) :
    connectionTrace (conformalConnectionSlot (fun i j=>((g x)⁻¹) i j) (writtenMatrix g x) v) c =
      2*v c := by
  have eq : conformalConnectionSlot (fun i j=>((g x)⁻¹) i j) (writtenMatrix g x) v =
      conformalDeltaSlot (fun i j=>((g x)⁻¹) i j) (writtenMatrix g x) v := by
    funext a b c
    exact actual_conformalConnection_kronecker g x hInv v a b c
  rw [eq]
  apply actual_conformal_trace_factor
  let q := (g x)⁻¹
  have P : (g x).mulVec (q.mulVec v)=v := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hInv,Matrix.one_mulVec]
  have E := congrFun P c
  change (∑ a,g x a c*(q.mulVec v) a)=v c
  rw [←E]
  change (∑ a,g x a c*(q.mulVec v) a)=∑ a,g x c a*(q.mulVec v) a
  exact Finset.sum_congr rfl (fun i _=>congrArg (fun z=>z*(q.mulVec v) i)
    (actual_writtenMetric_symm g x H i c))

#print axioms actual_scalar_covHessian_symmetric
#print axioms actual_raise_scalar_gradient_derivative
#print axioms actual_conformalConnection_kronecker
#print axioms actual_conformalConnection_trace_kronecker
end
end EMClassification.Tod3.StationaryRicci

