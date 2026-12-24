import C30RSeatHorizontalFuturePaths
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)}

def c30rNativeRankUndo (H:ClassificationInput (M:=M) (S:=S)) (s:ℝ) (x:M) : TVec x→L[ℝ]TVec x :=
  ContinuousLinearMap.id ℝ (TVec x)+c30rSourceLambda s • (H.g x (H.T x)).smulRight (H.T x)

theorem c30rNativeRankHasTrueInverse (s:ℝ) (hs:s∈Icc (0:ℝ) 1)
    (x:M) (hf:c30rOriginalF H x<1) (v:TVec x) :
    c30rNativeRankUndo H s x (c30rNativeFiberRank H s x v)=v ∧
      c30rNativeFiberRank H s x (c30rNativeRankUndo H s x v)=v := by
  let T:=H.T x
  let ξ:=H.g x T
  let l:=c30rSourceLambda s
  let q:=sharpQ l (c30rOriginalF H x)
  have safe:=c30rLambda_price s hs
  have q0:q≠0:=(sharp_parameters_positive _ _ safe.1 safe.2 hf).1.ne'
  have form:q=1+l*ξ T:= by change 1-l*(-H.g x T T)=_;ring
  have c (u:TVec x) : c30rNativeFiberRank H s x u=u-(l/q*ξ u) • T:=c30rNativeRankRead s x u
  have b (u:TVec x) : c30rNativeRankUndo H s x u=u+(l*ξ u) • T := by
    change u+(l • (ξ u • T))=_ ;rw [smul_smul]
  constructor
  · rw [b,c,map_sub,map_smul,smul_eq_mul]
    have E : l*(ξ v-l/q*ξ v*ξ T)=l/q*ξ v := by field_simp [q0];rw [form];ring
    rw [E,sub_add_cancel]
  · rw [c,b,map_add,map_smul,smul_eq_mul]
    have E : l/q*(ξ v+l*ξ v*ξ T)=l*ξ v := by field_simp [q0];rw [form];ring
    rw [E,add_sub_cancel_right]

def c30rNormFiberRankEquiv (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (x:M) (hf:c30rOriginalF H x<1) : TVec x≃L[ℝ]TVec x :=
  ContinuousLinearEquiv.equivOfInverse (c30rNativeFiberRank H s x) (c30rNativeRankUndo H s x)
    (fun u=>(c30rNativeRankHasTrueInverse s hs x hf u).1) (fun u=>(c30rNativeRankHasTrueInverse s hs x hf u).2)

def c30rAmbientDilation (r:ℝ) (rp:r≠0) : SpaceTimeModel≃L[ℝ]SpaceTimeModel :=
  ContinuousLinearEquiv.equivOfInverse (r • ContinuousLinearMap.id ℝ SpaceTimeModel) (r⁻¹ • ContinuousLinearMap.id ℝ SpaceTimeModel)
    (fun x=>by change r⁻¹ • (r • x)=x;rw [smul_smul,inv_mul_cancel₀ rp,one_smul])
    (fun x=>by change r • (r⁻¹ • x)=x;rw [smul_smul,mul_inv_cancel₀ rp,one_smul])

/-- Lorentz signature is proved intrinsically in the original tangent
fiber, by a specified invertible rank map and the genuine original
Lorentz orthonormal frame, on the whole physical regular domain. -/
theorem c30rGlobalSharpNativeLorentzFrame (Q:ActualNormalizedErnstPotentials H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1)
    (x:M) (hf:c30rOriginalF H x<1) :
    ∃ J:TVec x≃L[ℝ]SpaceTimeModel,∀ u v,c30rGlobalSharpTensor Q s x u v= -(J u 0*J v 0)+∑ i:Ix3,J u i.succ*J v i.succ := by
  obtain ⟨L,old⟩:=H.lorentz x
  let C:=c30rNativeFiberRank H s x
  let A:=c30rSharpFactor Q s x
  let r:=Real.sqrt A
  have ap:0<A:=(c30rGlobalSharpPrices Q s hs x hf).1
  have rp:r≠0:=(Real.sqrt_pos.mpr ap).ne'
  let K:=c30rNormFiberRankEquiv s hs x hf
  let J:=K.trans (L.trans (c30rAmbientDilation r rp))
  refine ⟨J,?_⟩
  intro u v
  have scal (w:TVec x) (i:Ix4):J w i=r*L (C w) i:=rfl
  rw [c30rNativeRankSharpCongruence Q s hs x hf,old]
  simp only [scal]
  have sq : r*r=A := by simpa [r,pow_two] using Real.sq_sqrt ap.le
  change A*(-(L (C u) 0*L (C v) 0)+∑ i:Ix3,L (C u) i.succ*L (C v) i.succ)=_
  rw [mul_add,Finset.mul_sum]
  have e (i:Ix4): A*(L (C u) i*L (C v) i)=r*L (C u) i*(r*L (C v) i):=by rw [←sq];ring
  simp only [mul_neg,e]

theorem c30rSharpIdentityAtOriginalParameter (Q:ActualNormalizedErnstPotentials H) :
    c30rGlobalSharpTensor Q 1=H.g := by
  funext x
  apply ContinuousLinearMap.ext;intro u
  apply ContinuousLinearMap.ext;intro v
  rw [c30rGlobalSharpEval]
  simp [c30rSharpFactor,c30rGlobalL,c30rRankWeight,c30rSourceLambda,sharpQ,sharpC,
    actualPhysicalD,actualPhysicalChi,denominator]

#print axioms c30rGlobalSharpNativeLorentzFrame
#print axioms c30rSharpIdentityAtOriginalParameter
end
end EMClassification.Tod4
