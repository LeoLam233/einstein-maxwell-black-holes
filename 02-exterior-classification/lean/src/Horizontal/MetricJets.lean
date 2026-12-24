import C30RSeatHorizontalShiftCurrent
import C30RSeatHorizontalRegularRoom
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}


theorem c30rScalarQuotientJet {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x:E} {f g:E→ℝ}
    (df:DifferentiableAt ℝ f x) (dg:DifferentiableAt ℝ g x) (nz:g x≠0):
    DifferentiableAt ℝ (fun y=>f y/g y) x := by
  simp only [div_eq_mul_inv]
  exact df.mul (dg.inv nz)

theorem c30rGlobalLInTrueRoomDifferentiable
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (z:SpaceTimeModel) (hz:c30rInsideSource H p z) (hf:c30rOriginalF H (c30rSourceRoom D p z)<1) :
    DifferentiableAt ℝ (fun x=>c30rGlobalL Q s (c30rSourceRoom D p x)) z := by
  let v:=c30rOldData D Q p
  let r:=c30rSourceRoom D p
  let l:=c30rSourceLambda s
  have den (x:SpaceTimeModel) (hx:c30rInsideSource H p x):c30rDataDen (s,v x)=sharpQ l (c30rOriginalF H (r x)):=by
    have clock:=c30rSourceClockIsOriginal D p x hx
    change 1+l*(H.g (r x) (mfderiv STModel STModel r x (eAxis 0)) (mfderiv STModel STModel r x (eAxis 0)))=
      1-l*(-H.g (r x) (H.T (r x)) (H.T (r x)))
    rw [clock];ring
  have nz:c30rDataDen (s,v z)≠0:=(den z hz).trans_ne ((sharp_parameters_positive _ _ (c30rLambda_price s hs).1 (c30rLambda_price s hs).2 hf).1.ne')
  have dm:DifferentiableAt ℝ (fun d:C30ROldData=>c30rDataRealD (s,d)) (v z):=by unfold c30rDataRealD;fun_prop
  have dk:DifferentiableAt ℝ (fun d:C30ROldData=>c30rDataDen (s,d)) (v z):=by change DifferentiableAt ℝ (fun d:C30ROldData=>1+c30rSourceLambda s*d.1 0 0) (v z);fun_prop
  have dl:DifferentiableAt ℝ (fun d:C30ROldData=>c30rDataL (s,d)) (v z):=by
    change DifferentiableAt ℝ (fun d:C30ROldData=>c30rDataRealD (s,d)/c30rDataDen (s,d)) (v z)
    exact c30rScalarQuotientJet dm dk nz
  have eq:(fun x=>c30rGlobalL Q s (r x))=ᶠ[𝓝 z](fun x=>c30rDataL (s,v x)):=by
    filter_upwards [(c30rInsideSourceOpen H p).mem_nhds hz] with x hx
    unfold c30rDataL c30rGlobalL;rw [den x hx,c30rDataRealDEqualsOriginal D Q p s x hx]
  exact (dl.comp z (c30rOldDataDifferentiable D Q p z hz)).congr_of_eventuallyEq eq

theorem c30rNativeShearGramDifferentiable (G:Cov2) (f:GraphSlopeField) (z:SpaceTimeModel)
    (dg:MetricJetAt G z) (fd:DifferentiableAt ℝ f z) (i j:Ix3):
    DifferentiableAt ℝ (fun x=>c30rInducedSharpGram G f x i j) z := by
  have col (a:Ix3) (k:Ix4):DifferentiableAt ℝ (fun y=>c30rGraphTangentColumn (f y) a k) z:=by
    change DifferentiableAt ℝ (fun y=>eAxis a.succ k+f y a*eAxis 0 k) z
    exact (differentiableAt_const (eAxis a.succ k)).add ((differentiableAt_pi.mp fd a).mul_const _)
  simp_rw [c30rSharpGramIsOnTheActualGraphColumns,chartB_eval]
  apply DifferentiableAt.fun_sum;intro a ha
  apply DifferentiableAt.fun_sum;intro k hk
  exact (dg a k).mul ((col i a).mul (col j k))

theorem c30rTrueHorizontalGramSymmetric (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (w:SpaceModel→ℝ) (b:SpaceModel):
    (c30rTrueInducedHorizontalGram D Q p s w b).transpose=c30rTrueInducedHorizontalGram D Q p s w b := by
  let y:=c30rLocalGraphInSpacetime D p w b
  let U:=fun i:Ix3=>mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p w) b (endUnitAxis i)
  let T:=H.T y
  ext i j
  change _*(H.g y (U j) (U i)-_*(H.g y T (U j)*H.g y T (U i)))=
    _*(H.g y (U i) (U j)-_*(H.g y T (U i)*H.g y T (U j)))
  rw [actualMetric_symmetry H.g H.lorentz y (U j) (U i),mul_comm (H.g y T (U j))]

/-- The components of the original h on the actual section are differentiable
from its height and the original fields, not an extra stationary-gauge input. -/
theorem c30rTrueHorizontalGramDifferentiable (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:ContDiffAt ℝ 2 w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b))
    (i j:Ix3):DifferentiableAt ℝ (fun x=>c30rTrueInducedHorizontalGram D Q p s w x i j) b := by
  let G:=c30rGSharpFromOriginal D Q p s
  let r:=c30rHeightPoint w
  let z:=r b
  let f:=c30rHeightSlope w
  let L:=fun x=>c30rGlobalL Q s (c30rLocalGraphInSpacetime D p w x)
  let h:=c30rTrueInducedHorizontalGram D Q p s w
  have d:=wd.differentiableAt (by norm_num)
  have up:HasFDerivAt r _ b:=actualAxisRepack.symm.toContinuousLinearMap.hasFDerivAt.comp b (d.hasFDerivAt.prodMk (hasFDerivAt_id b))
  have dd:DifferentiableAt ℝ (fderiv ℝ w) b:=(wd.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have xc:c30rSpatialProjection z=b:=c30rHeightPoint_spatial w b
  have fd:DifferentiableAt ℝ f z:=(c30rPhysicalHeightHessianJet w z (xc.symm ▸ dd)).1
  have gd:DifferentiableAt ℝ G z:=(c30rRealParameterFderivFormula D Q p z hz hf s hs).1
  have ds:=c30rNativeShearGramDifferentiable G f z (fun i j=>differentiableAt_pi.mp (differentiableAt_pi.mp gd i) j) fd i j
  have dl:DifferentiableAt ℝ L b:=by
    change DifferentiableAt ℝ ((fun x=>c30rGlobalL Q s (c30rSourceRoom D p x)) ∘ r) b
    exact (c30rGlobalLInTrueRoomDifferentiable D Q p s hs z hz hf).comp b up.differentiableAt
  have lp:0<L b:=c30rTrueGlobalLPositive Q s hs _ hf
  have coeff:DifferentiableAt ℝ (fun x=>L x^(-(2/3):ℝ)) b:=dl.rpow_const (Or.inl lp.ne')
  have main:DifferentiableAt ℝ (fun x=>c30rInducedSharpGram G f (r x) i j/(L x)^(-(2/3):ℝ)) b:=by
    have arr:DifferentiableAt ℝ ((fun x=>c30rInducedSharpGram G f x i j) ∘ r) b:=ds.comp b up.differentiableAt
    exact c30rScalarQuotientJet (f:=fun x=>c30rInducedSharpGram G f (r x) i j) (g:=fun x=>L x^(-(2/3):ℝ)) arr coeff (Real.rpow_pos_of_pos lp _).ne'
  apply main.congr_of_eventuallyEq
  filter_upwards [c30rTrueHorizontalGraphChamberAt D Q p s hs w b wd hz hf hp] with x k
  have gram:=congrArg (fun A:Matrix Ix3 Ix3 ℝ=>A i j) (c30rTrueTwoInducedGraphGrams D Q p s w x k.1 k.2.1)
  change h x i j=c30rInducedSharpGram G f (r x) i j/(L x)^(-(2/3):ℝ)
  apply (eq_div_iff (Real.rpow_pos_of_pos (c30rTrueGlobalLPositive Q s hs _ k.2.2.1) _).ne').mpr
  change c30rInducedSharpGram G f (r x) i j=(L x)^(-(2/3):ℝ)*h x i j at gram
  rw [gram,mul_comm]

#print axioms c30rTrueHorizontalGramDifferentiable
end
end EMClassification.Tod4
