import C30RSeatHorizontalGlobalTensor
import C30RSeatHorizontalPhysicalGap
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)}

def c30rNativeFiberRank (H : ClassificationInput (M:=M) (S:=S)) (s:ℝ) (x:M) : TVec x→L[ℝ]TVec x :=
  (ContinuousLinearMap.id ℝ (TVec x))-(c30rSourceLambda s/sharpQ (c30rSourceLambda s) (c30rOriginalF H x)) • (H.g x (H.T x)).smulRight (H.T x)

theorem c30rNativeRankRead (s:ℝ) (x:M) (v:TVec x) :
    c30rNativeFiberRank H s x v=v-((c30rSourceLambda s/sharpQ (c30rSourceLambda s) (c30rOriginalF H x))*H.g x (H.T x) v) • H.T x := by
  change v-(c30rSourceLambda s/sharpQ (c30rSourceLambda s) (c30rOriginalF H x)) • (H.g x (H.T x) v • H.T x)=_
  rw [smul_smul]

theorem c30rNativeRankSharpCongruence (Q : ActualNormalizedErnstPotentials H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1)
    (x:M) (hf:c30rOriginalF H x<1) (v w:TVec x) :
    c30rGlobalSharpTensor Q s x v w=c30rSharpFactor Q s x * H.g x (c30rNativeFiberRank H s x v) (c30rNativeFiberRank H s x w) := by
  let T:=H.T x
  let f:=c30rOriginalF H x
  let l:=c30rSourceLambda s
  let q:=sharpQ l f
  obtain ⟨l0,l1⟩:=c30rLambda_price s hs
  have q0:q≠0:=(sharp_parameters_positive l f l0 l1 hf).1.ne'
  have pair : H.g x v T=H.g x T v := actualMetric_symmetry H.g H.lorentz x v T
  have tt : H.g x T T= -f:= by simp [f,c30rOriginalF,T]
  rw [c30rGlobalSharpEval,c30rNativeRankRead,c30rNativeRankRead]
  congr 1
  change H.g x v w-(sharpC l f/q^2)*(H.g x T v*H.g x T w)=H.g x (v-(l/q*H.g x T v) • T) (w-(l/q*H.g x T w) • T)
  simp only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,pair,tt]
  have ff : l*(2-l*f)=2*l*q+l^2*f := by dsimp [q,sharpQ];ring
  unfold sharpC
  rw [ff]
  field_simp [q0]
  ring

/-- Every *original* future-directed timelike tangent is future-directed
for the auxiliary sharp metric with respect to the same observer.
No global timelikeness of the stationary generator T is assumed. -/
theorem c30rNativeSharpFutureForOriginalObserver (Q : ActualNormalizedErnstPotentials H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1)
    (x:M) (hf:c30rOriginalF H x<1) (V v:TVec x)
    (Vt:H.g x V V<0) (vt:H.g x v v<0) (future:H.g x v V<0) :
    c30rGlobalSharpTensor Q s x v v<0 ∧ c30rGlobalSharpTensor Q s x v V<0 := by
  let B:=c30rGlobalSharpTensor Q s x
  let g:=H.g x
  let C:=c30rNativeFiberRank H s x
  let A:=c30rSharpFactor Q s x
  have ap : 0<A := (c30rGlobalSharpPrices Q s hs x hf).1
  have cov (u w:TVec x) : B u w=A*g (C u) (C w) := c30rNativeRankSharpCongruence Q s hs x hf u w
  have bv : B v v<0 := c30rGlobalSharpPreservesOriginalTimelike Q s hs x hf v vt
  have bV : B V V<0 := c30rGlobalSharpPreservesOriginalTimelike Q s hs x hf V Vt
  refine ⟨bv,?_⟩
  by_contra notFuture
  have nn : 0≤B v V := le_of_not_gt notFuture
  let a:= -(B v V)/(B V V)
  have non : 0≤a:=by
    have as : a=(B v V)/(-(B V V)) := by simp [a,div_neg,neg_div]
    rw [as];exact div_nonneg nn (neg_nonneg.mpr bV.le)
  let z:=v+a • V
  have oz : B z V=0 := by
    change B (v+a • V) V=0
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    unfold a;field_simp [bV.ne];ring
  have vz : g z z<0 := by
    have sym:g V v=g v V:=actualMetric_symmetry H.g H.lorentz x V v
    change g (v+a • V) (v+a • V)<0
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,sym]
    have h1:=mul_nonpos_of_nonneg_of_nonpos non future.le
    have h2:=mul_nonpos_of_nonneg_of_nonpos non (mul_nonpos_of_nonneg_of_nonpos non Vt.le)
    rw [mul_add]
    linarith only [vt,h1,h2]
  have bz : B z z<0:=c30rGlobalSharpPreservesOriginalTimelike Q s hs x hf z vz
  rw [cov] at bV bz oz
  have vneg : g (C V) (C V)<0 := by
    by_contra! h;exact (not_lt_of_ge (mul_nonneg ap.le h)) bV
  have zneg : g (C z) (C z)<0 := by
    by_contra! h;exact (not_lt_of_ge (mul_nonneg ap.le h)) bz
  have ort : g (C z) (C V)=0 := (mul_eq_zero.mp oz).resolve_left ap.ne'
  have nz : C z≠0 := by intro h;rw [h] at zneg;simp at zneg
  have positive:=actualTimelikeOrthogonalPositive H.g H.lorentz x (C V) (C z) vneg ort nz
  exact (not_lt_of_ge positive.le) zneg

/-- The *same curve* and its original velocity are a positive-parameter
and endpoint timelike piece. The only location condition is membership
in the genuine regular domain passed by the true curve. -/
theorem c30rSamePhysicalTimelikeCurveForEverySharpParameter (Q : ActualNormalizedErnstPotentials H)
    (V:(x:M)→TVec x) (c:ℝ→M) (cc:ContinuousOn c (Icc (0:ℝ) 1))
    (truePath : ∀ t∈Ioo (0:ℝ) 1,MDifferentiableAt RModel STModel c t ∧
      c30rOriginalF H (c t)<1 ∧ H.g (c t) (V (c t)) (V (c t))<0 ∧ FutureTimelike H.g V (c t) (velocity c t)) :
    ∀ s∈Icc (0:ℝ) 1,TimelikePiece (c30rGlobalSharpTensor Q s) V (c 0) (c 1) := by
  intro s hs
  refine ⟨c,rfl,rfl,cc,?_⟩
  intro t ht
  obtain ⟨d,f,observer,time,orient⟩:=truePath t ht
  exact ⟨d,c30rNativeSharpFutureForOriginalObserver Q s hs _ f _ _ observer time orient⟩

#print axioms c30rNativeRankSharpCongruence
#print axioms c30rSamePhysicalTimelikeCurveForEverySharpParameter
end
end EMClassification.Tod4
