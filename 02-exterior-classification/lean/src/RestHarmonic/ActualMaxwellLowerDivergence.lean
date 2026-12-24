import integration_tod3.StationaryActualMaxwellNoCurrent
import TOD4_KOMAR_CONTRACTED_RAISE_R3
import integration_tod3.RestActualHarmonicDensityBridge

/-! True Maxwell co-closedness lowered on the same Lorentz metric.
This is the actual input to the stationary Ernst scalar source,
not a separate covariant divergence tensor. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Tod4 StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem rest_actual_raised_two_skew
    (g B : Cov2) (x : SpaceTimeModel) (s : ∀ i j,B x i j= -B x j i) :
    ∀ i j,raiseTwo g B x i j= -raiseTwo g B x j i := by
  have H : (B x).transpose= -B x := by
    ext i j
    exact s j i
  have P : (raiseTwo g B x).transpose= -raiseTwo g B x := by
    rw [raiseTwo_matrix_product,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,H]
    simp only [Matrix.mul_neg,Matrix.neg_mul,mul_assoc]
  exact fun i j=>congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M j i) P

def restLowerMaxwellTrace (Q : Matrix Ix4 Ix4 ℝ) (A : Ix4→Matrix Ix4 Ix4 ℝ) (d : Ix4) : ℝ :=
  ∑ a : Ix4,∑ k : Ix4,Q a k*A a k d

theorem rest_same_Maxwell_raise_trace (Q : Matrix Ix4 Ix4 ℝ)
    (A : Ix4→Matrix Ix4 Ix4 ℝ) (c : Ix4) :
    (∑ a : Ix4,(Q*A a*Q.transpose) a c)=(Q.mulVec (restLowerMaxwellTrace Q A)) c := by
  have E (a : Ix4) :
      (Q*A a*Q.transpose) a c=∑ d : Ix4,∑ k : Ix4,Q a k*A a k d*Q c d := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  simp_rw [E]
  rw [Finset.sum_comm]
  change (∑ d : Ix4,∑ a : Ix4,∑ k : Ix4,Q a k*A a k d*Q c d)=
    ∑ d : Ix4,Q c d*(∑ a : Ix4,∑ k : Ix4,Q a k*A a k d)
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun d _=>Finset.sum_congr rfl (fun a _=>
    Finset.sum_congr rfl (fun k _=>by ring)))

theorem rest_actual_covariant_Maxwell_lower_trace_zero
    (g B : Cov2) (x : SpaceTimeModel)
    (hconn : MetricConnectionAt g x)
    (hG : MetricJetAt g x) (hB : MetricJetAt B x)
    (hQ : MetricJetAt (fun y=>(g y)⁻¹) x)
    (hInv : ∀ᶠ y in 𝓝 x,IsUnit (g y).det)
    (hSym : (g x).transpose=g x) (hNeg : ∀ᶠ y in 𝓝 x,(g y).det<0)
    (hSk : ∀ᶠ y in 𝓝 x,∀ i j,B y i j= -B y j i)
    (hMax : ∀ i j k,exteriorDerivative (hodgeTwo g B) x i j k=0) :
    ∀ d,restLowerMaxwellTrace (g x)⁻¹ (chartLowerTwoNabla g B x) d=0 := by
  let Q : Cov2 := fun y=>(g y)⁻¹
  let q := Q x
  let A := chartLowerTwoNabla g B x
  let L := restLowerMaxwellTrace q A
  have raised : MetricJetAt (raiseTwo g B) x := by
    rw [show raiseTwo g B=(fun y=>Q y*B y*(Q y).transpose) from funext (raiseTwo_matrix_product g B)]
    exact actualChartMatrixJet_mul _ _ x (actualChartMatrixJet_mul _ _ x hQ hB) (fun i j=>hQ j i)
  have sk : ∀ᶠ y in 𝓝 x,∀ i j,raiseTwo g B y i j= -raiseTwo g B y j i :=
    hSk.mono (fun y h=>rest_actual_raised_two_skew g B y h)
  have zero (c : Ix4) : (∑ a : Ix4,chartUpperTwoNabla g (raiseTwo g B) x a a c)=0 := by
    rw [chartUpperTwoTrace_divergence g (raiseTwo g B) x c hconn.torsion sk.self_of_nhds]
    exact actual_Maxwell_raised_columns_zero g B x hG hSym hNeg.self_of_nhds hNeg raised sk hMax c
  have qL : q.mulVec L=0 := by
    funext c
    have V := zero c
    simp_rw [actualCovariantDerivative_raiseTwo g B x _ hconn hG hB hQ hInv] at V
    change (∑ a : Ix4,(q*A a*q.transpose) a c)=0 at V
    rwa [rest_same_Maxwell_raise_trace] at V
  have Qinv : g x*q=1 := Matrix.mul_nonsing_inv _ hInv.self_of_nhds
  have V := congrArg (fun u=> (g x).mulVec u) qL
  rw [Matrix.mulVec_mulVec,Qinv,Matrix.one_mulVec,Matrix.mulVec_zero] at V
  exact fun d=>congrFun V d

theorem rest_actual_two_covariant_derivative_skew
    (g B : Cov2) (x : SpaceTimeModel) (a : Ix4)
    (hSk : ∀ᶠ y in 𝓝 x,∀ i j,B y i j= -B y j i) :
    ∀ i j,chartLowerTwoNabla g B x a i j= -chartLowerTwoNabla g B x a j i := by
  let P := chartMatrixPartial B x a
  let C := chartConnectionMatrix g x a
  have S : (B x).transpose= -B x := by
    ext i j
    exact hSk.self_of_nhds j i
  have Psk : P.transpose= -P := by
    ext i j
    have E : (fun y=>B y j i)=ᶠ[𝓝 x] (fun y=>-B y i j) := hSk.mono (fun y h=>h j i)
    change chartPartial (fun y=>B y j i) x a= -chartPartial (fun y=>B y i j) x a
    unfold chartPartial
    rw [E.fderiv_eq,fderiv_fun_neg,neg_apply]
  have A : (P-C.transpose*B x-B x*C).transpose= -(P-C.transpose*B x-B x*C) := by
    simp only [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_transpose,S,Psk,Matrix.neg_mul,Matrix.mul_neg]
    abel
  exact fun i j=>congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M j i) A

#print axioms rest_same_Maxwell_raise_trace
#print axioms rest_actual_covariant_Maxwell_lower_trace_zero
#print axioms rest_actual_two_covariant_derivative_skew
end
end EMClassification.Tod3.RestHarmonic
