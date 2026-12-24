import integration_tod3.StationaryActualMaxwellNoCurrent
import integration_tod3.StationaryCovariantProducts
import TOD4_KOMAR_CONTRACTED_RAISE_R3

/-! The double-raised divergence read from d⋆B=0 is lowered
with the inverse of the same metric. Its sign is tracked because
the mixed source in the Ricci formula raises the second slot:
B_b{}^i, not B^i{}_b with B written in its opposite order. -/
namespace EMClassification.Tod3.StationaryRicci
open Filter
open scoped Topology BigOperators
open Tod4
noncomputable section

def actualMixedForm (g B : Cov2) (x : SpaceTimeModel) : Matrix I I ℝ :=
  (g x)⁻¹*(B x).transpose

theorem actual_covDEndomorphism_matrix (g A : Cov2) (x : SpaceTimeModel) (d i b : I) :
    covDEndomorphism (fun a p q=>christoffel g x a p q) (fun i b=>A x i b)
      (fun d i b=>chartPartial (fun y=>A y i b) x d) d i b =
    (chartMatrixPartial A x d+chartConnectionMatrix g x d*A x-A x*chartConnectionMatrix g x d) i b := by
  simp only [covDEndomorphism,chartMatrixPartial,chartConnectionMatrix,norm_chartGamma_axes,
    Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply]
  rw [Finset.sum_sub_distrib]
  have S : (∑ k,christoffel g x k d b*A x i k)=(∑ k,A x i k*christoffel g x k d b) :=
    Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
  rw [S]
  ring

theorem actual_mixedForm_covDerivative
    (g B : Cov2) (x : SpaceTimeModel) (d i b : I)
    (h : MetricConnectionAt g x) (hg : MetricJetAt g x) (hB : MetricJetAt B x)
    (hq : MetricJetAt (fun y=>(g y)⁻¹) x) (hinv : ∀ᶠ y in 𝓝 x,IsUnit (g y).det) :
    covDEndomorphism (fun a p q=>christoffel g x a p q) (fun i b=>actualMixedForm g B x i b)
      (fun d i b=>chartPartial (fun y=>actualMixedForm g B y i b) x d) d i b =
      ((g x)⁻¹*(chartLowerTwoNabla g B x d).transpose) i b := by
  rw [actual_covDEndomorphism_matrix g (actualMixedForm g B)]
  let Q : Cov2 := fun y=>(g y)⁻¹
  let R : Cov2 := fun y=>(B y).transpose
  let A := chartConnectionMatrix g x d
  let q := Q x
  let T := B x
  let P := chartMatrixPartial B x d
  have hR : MetricJetAt R x := fun i j=>hB j i
  have he : chartMatrixPartial R x d=P.transpose := rfl
  have hQ : chartMatrixPartial Q x d= -(A*q+q*A.transpose) :=
    trueInverseMetricPartial_reads_connection g x d h hg hq hinv
  change (chartMatrixPartial (fun y=>Q y*R y) x d+A*(q*T.transpose)-(q*T.transpose)*A) i b=_
  rw [chartMatrixPartial_mul Q R x d hq hR,hQ,he]
  change ((-(A*q+q*A.transpose))*T.transpose+q*P.transpose+
      A*(q*T.transpose)-(q*T.transpose)*A) i b =
    (q*(P-A.transpose*T-T*A).transpose) i b
  simp only [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_transpose]
  noncomm_ring
  simp only [Matrix.add_apply]
  ring

theorem actual_lowerNabla_skew
    (g B : Cov2) (x : SpaceTimeModel) (d : I)
    (hs : ∀ᶠ y in 𝓝 x,(B y).transpose= -B y) :
    (chartLowerTwoNabla g B x d).transpose= -chartLowerTwoNabla g B x d := by
  have hp : (chartMatrixPartial B x d).transpose= -chartMatrixPartial B x d := by
    ext i j
    have eq : (fun y=>B y j i)=ᶠ[𝓝 x] (fun y=> -B y i j) :=
      hs.mono (fun _ hk=>congrArg (fun M : Matrix I I ℝ=>M i j) hk)
    change chartPartial (fun y=>B y j i) x d= -chartPartial (fun y=>B y i j) x d
    unfold chartPartial
    rw [eq.fderiv_eq]
    change (fderiv ℝ (-(fun y=>B y i j)) x) (eAxis d)=_
    rw [fderiv_neg]
    rfl
  unfold chartLowerTwoNabla
  simp only [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_transpose,
    hs.self_of_nhds,hp]
  noncomm_ring

theorem actual_mixed_current_from_Maxwell
    (g B : Cov2) (x : SpaceTimeModel) (h : MetricConnectionAt g x)
    (hg : MetricJetAt g x) (hB : MetricJetAt B x)
    (hq : MetricJetAt (fun y=>(g y)⁻¹) x) (hinv : ∀ᶠ y in 𝓝 x,IsUnit (g y).det)
    (hs : ∀ᶠ y in 𝓝 x,(B y).transpose= -B y)
    (hneg : ∀ᶠ y in 𝓝 x,(g y).det<0)
    (hMaxwell : ∀ i j k,exteriorDerivative (hodgeTwo g B) x i j k=0) (b : I) :
    (∑ i,covDEndomorphism (fun a p q=>christoffel g x a p q) (fun i b=>actualMixedForm g B x i b)
      (fun d i b=>chartPartial (fun y=>actualMixedForm g B y i b) x d) i i b)=0 := by
  let q := (g x)⁻¹
  let N := fun i=>chartLowerTwoNabla g B x i
  let L : I→ℝ := fun b=>∑ i,(q*N i) i b
  have hsRaise : ∀ᶠ y in 𝓝 x,∀ a b,raiseTwo g B y a b= -raiseTwo g B y b a := by
    filter_upwards [hs] with y hy
    have ht : (raiseTwo g B y).transpose= -raiseTwo g B y := by
      rw [raiseTwo_matrix_product,Matrix.transpose_mul,Matrix.transpose_mul,
        Matrix.transpose_transpose,hy]
      noncomm_ring
    intro a b
    exact congrArg (fun M : Matrix I I ℝ=>M b a) ht
  have htSym : (g x).transpose=g x := by
    ext i j
    simpa only [Matrix.transpose_apply,chartB_axes] using h.symm (eAxis j) (eAxis i)
  have hRaised : MetricJetAt (raiseTwo g B) x := by
    let Q : Cov2 := fun y=>(g y)⁻¹
    have hQt : MetricJetAt (fun y=>(Q y).transpose) x := fun i j=>hq j i
    have eq : raiseTwo g B=(fun y=>Q y*B y*(Q y).transpose) := funext (raiseTwo_matrix_product g B)
    rw [eq]
    exact actualChartMatrixJet_mul _ _ x (actualChartMatrixJet_mul Q B x hq hB) hQt
  have hCurrent (c : I) := actual_Maxwell_raised_columns_zero g B x hg htSym
    hneg.self_of_nhds hneg hRaised hsRaise hMaxwell c
  have hTrace (c : I) : (∑ i,(q*N i*q.transpose) i c)=0 := by
    have hf := (chartUpperTwoTrace_divergence g (raiseTwo g B) x c h.torsion hsRaise.self_of_nhds)
    change (∑ i,chartUpperTwoNabla g (raiseTwo g B) x i i c)=
      chartVectorDivergence g (raisedColumn g B c) x at hf
    rw [hCurrent] at hf
    simpa only [actualCovariantDerivative_raiseTwo g B x _ h hg hB hq hinv] using hf
  have hQL : q.mulVec L=0 := by
    funext c
    change (∑ d,q c d*(∑ i,(q*N i) i d))=0
    rw [←hTrace c]
    simp only [Finset.mul_sum,Matrix.mul_apply,Matrix.transpose_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro d _
    rw [←Finset.mul_sum,mul_comm]
  have hL : L=0 := by
    have H := congrArg (fun v=>(g x).mulVec v) hQL
    rw [Matrix.mulVec_mulVec,show g x*q=1 from Matrix.mul_nonsing_inv _ hinv.self_of_nhds,
      Matrix.one_mulVec,Matrix.mulVec_zero] at H
    exact H
  have he (i : I) : (q*(N i).transpose) i b= -(q*N i) i b := by
    rw [actual_lowerNabla_skew g B x i hs,Matrix.mul_neg,Matrix.neg_apply]
  simp only [actual_mixedForm_covDerivative g B x _ _ _ h hg hB hq hinv]
  change (∑ i,(q*(N i).transpose) i b)=0
  simp only [he,Finset.sum_neg_distrib]
  change -L b=0
  rw [hL]
  exact neg_zero

#print axioms actual_mixedForm_covDerivative
#print axioms actual_lowerNabla_skew
#print axioms actual_mixed_current_from_Maxwell
end
end EMClassification.Tod3.StationaryRicci

