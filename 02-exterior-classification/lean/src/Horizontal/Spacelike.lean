import C30RSeatHorizontalGraphNormal
import C30RSeatHorizontalLorentz
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}

theorem c30rTrueSourceTangentNonzeroOfPositiveGraph
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H) (s:ℝ)
    (f:GraphSlopeField) (z:SpaceTimeModel) (hz:c30rInsideSource H p z) (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) f z)
    (u:SpaceTimeModel) (ne:u≠0) : mfderiv STModel STModel (c30rSourceRoom D p) z u≠0 := by
  let G:=c30rGSharpFromOriginal D Q p s
  let J:=mfderiv STModel STModel (c30rSourceRoom D p) z
  have gu:=c30rPressure_forces_metric_nonsingular G f z hp
  intro h
  have rows (i:Ix4):chartB G z (eAxis i) u=0:=by
    rw [c30rTrueSharpChartAllTangentRead D Q p s z hz,h,map_zero]
  have zu:(G z) *ᵥ (fun j=>u j)=0:=by
    funext i
    apply Eq.trans _ (rows i)
    rw [chartB_eval]
    have ea (k a:Ix4):eAxis k a=if a=k then (1:ℝ) else 0:=rfl
    change (∑ j,G z i j*u j)=_
    simp only [ea,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero]
    simp
  have zr:=congrArg (fun v:V4=>(G z)⁻¹ *ᵥ v) zu
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ gu,Matrix.one_mulVec,Matrix.mulVec_zero] at zr
  apply ne;ext i
  exact congrFun zr i

theorem c30rTrueSharpPerpendicularIsPositive
    (Q:ActualNormalizedErnstPotentials H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (x:M) (hf:c30rOriginalF H x<1)
    (n v:TVec x) (un:c30rGlobalSharpTensor Q s x n n= -1) (ort:c30rGlobalSharpTensor Q s x n v=0) (nz:v≠0) :
    0<c30rGlobalSharpTensor Q s x v v := by
  let R:=c30rNativeFiberRank H s x
  let C:=c30rSharpFactor Q s x
  have cp:0<C:=(c30rGlobalSharpPrices Q s hs x hf).1
  have nn:H.g x (R n) (R n)<0:=by
    have hh:C*H.g x (R n) (R n)= -1:=(c30rNativeRankSharpCongruence Q s hs x hf n n).symm.trans un
    exact neg_of_mul_neg_right (hh.trans_lt (by norm_num)) cp.le
  have o:H.g x (R v) (R n)=0:=by
    rw [actualMetric_symmetry H.g H.lorentz x (R v) (R n)]
    exact (mul_eq_zero.mp ((c30rNativeRankSharpCongruence Q s hs x hf n v).symm.trans ort)).resolve_left cp.ne'
  have nv:R v≠0:=by
    intro e
    have inv:=(c30rNativeRankHasTrueInverse s hs x hf v).1
    change c30rNativeRankUndo H s x (R v)=v at inv
    rw [e,map_zero] at inv;exact nz inv.symm
  rw [c30rNativeRankSharpCongruence Q s hs x hf]
  exact mul_pos cp (actualTimelikeOrthogonalPositive H.g H.lorentz x _ _ nn o nv)

theorem c30rActualSharpGraphIsSpacelikeOnAllOriginalTangents
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:DifferentiableAt ℝ w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b)) (u:SpaceModel) (non:u≠0) :
    let y:=c30rLocalGraphInSpacetime D p w b
    let U:=mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p w) b u
    0<c30rGlobalSharpTensor Q s y U U ∧ 0<H.g y U U := by
  intro y U
  let z:=c30rHeightPoint w b
  let r:=c30rSourceRoom D p
  let J:=mfderiv STModel STModel r z
  let v:=fderiv ℝ (c30rHeightPoint w) b u
  have dv:v=actualAxisRepack.symm (fderiv ℝ w b u,u):=actualGraph_same_tilted_repack_immersion_true_differential w b u wd
  have vn:v≠0:=by
    intro h
    have eq:=congrArg (fun z:SpaceTimeModel=>(actualAxisRepack z).2) h
    rw [dv,ContinuousLinearEquiv.apply_symm_apply,map_zero] at eq
    exact non eq
  have up:HasFDerivAt (c30rHeightPoint w) _ b:=actualAxisRepack.symm.toContinuousLinearMap.hasFDerivAt.comp b (wd.hasFDerivAt.prodMk (hasFDerivAt_id b))
  have comp:=mfderiv_comp_apply (I:=CutModel) (I':=STModel) (I'':=STModel) b ((c30rSourceRoomSmooth D p z hz).mdifferentiableAt (by simp)) up.differentiableAt.mdifferentiableAt u
  have uv:U=J v:=comp.trans (congrArg (fun t:SpaceTimeModel=>J t) (DFunLike.congr_fun up.differentiableAt.hasFDerivAt.hasMFDerivAt.mfderiv u))
  have nu:U≠0:=uv ▸ c30rTrueSourceTangentNonzeroOfPositiveGraph D Q p s _ z hz hp v vn
  obtain ⟨un,orth,_⟩:=c30rTrueStationaryGraphUnitNormal D Q p s w b wd hz hp
  have sp:=c30rTrueSharpPerpendicularIsPositive Q s hs y hf _ U un (orth u) nu
  exact ⟨sp,c30rTrueSharpSpacelikeIsOriginal Q s hs y hf U sp⟩

#print axioms c30rActualSharpGraphIsSpacelikeOnAllOriginalTangents
end
end EMClassification.Tod4
