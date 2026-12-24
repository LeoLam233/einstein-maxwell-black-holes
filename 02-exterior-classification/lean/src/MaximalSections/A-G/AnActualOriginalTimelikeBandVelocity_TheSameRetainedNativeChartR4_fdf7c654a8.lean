import C30RTod5TheOneTrueSignedBandPaysItsWholeContinuousPhysicalDirectionalPathBookR5
import integration_tod3.RecoveryActualOriginalForwardMetricOnTheNativeGraphSuppliesTheHarmonicADMStaticRead

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
variable {M B Y C:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace B] [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [TopologicalSpace Y] [ChartedSpace C Y]
local notation "IAng" => 𝓘(ℝ,C)
local notation "IProd" => (RModel.prod IAng)

/-- At the same retained original event, a physical co-rotating
curve is timelike exactly for the actual time-one vector used in
the causal path book. There is no assumption that the stationary
Killing field on that portion is itself timelike. -/
theorem c30rTod5_the_original_band_curve_pays_the_actual_native_time_one_tangent_in_its_same_retained_room
    (g:MetricField M)(V:E→M)(e:OpenPartialHomeomorph B SpaceModel)
    (ec:e∈IsManifold.maximalAtlas CutModel ∞ B)
    (G:ℝ×Y→B)(r:ℝ)(y:Y)
    (gd:MDifferentiableAt IProd CutModel G (r,y))
    (P:StationaryFlow Y)
    (pd:MDifferentiableAt RModel IAng (fun t:ℝ=>P.eval t y) 0)
    (m:ℝ)(es:G (r,y)∈e.source)(c:ℝ→M):
    let x:=actualAxisRepack.symm (0,e (G (r,y)))
    let q(t:ℝ):E:=actualAxisRepack.symm (t,e (G (r,P.eval (-m*t) y)))
    let Y₀:=mfderiv RModel IAng (fun t:ℝ=>P.eval t y) 0 (1:ℝ)
    let v:=(-m) • (mfderiv IProd CutModel G (r,y) (0,Y₀))
    let U:=actualAxisRepack.symm ((1:ℝ),mfderiv CutModel CutModel e (G (r,y)) v)
    MDifferentiableAt STModel STModel V x →
    (c=ᶠ[𝓝 0] (V∘q)) →
    actualFillingPair4 (restMassActualNativeSpacetimeTensorPull V g x) U U=
      g (c 0) (velocity c 0) (velocity c 0) :=by
  intro x q Y₀ v U vd eq
  let A(t:ℝ):Y:=P.eval t y
  let b(t:ℝ):ℝ:=(-m)*t
  let D(t:ℝ):ℝ×Y:=(r,A (b t))
  let A':ℝ→L[ℝ]C:=mfderiv RModel IAng A 0
  let T:ℝ→L[ℝ]ℝ:=(-m) • ContinuousLinearMap.id ℝ ℝ
  have b₀:b 0=0:=mul_zero _
  have bd:HasMFDerivAt RModel RModel b 0 T:=
    ((hasFDerivAt_id (0:ℝ)).const_smul (-m)).hasMFDerivAt
  have ad:HasMFDerivAt RModel IAng A (b 0) A':=b₀.symm ▸ pd.hasMFDerivAt
  have hd:HasMFDerivAt RModel IProd D 0
      ((0:ℝ→L[ℝ]ℝ).prod (A'.comp T)):=
    (hasMFDerivAt_const (I:=RModel) (I':=RModel) r (0:ℝ)).prodMk (ad.comp 0 bd)
  have D₀:D 0=(r,y):=by change (r,A (b 0))=_;rw [b₀];exact congrArg (Prod.mk r) (P.zero y)
  have eg:= (contMDiffAt_of_mem_maximalAtlas ec es).mdifferentiableAt (by simp)
  have ex:HasMFDerivAt IProd 𝓘(ℝ,SpaceModel) (e∘G) (D 0)
      ((mfderiv CutModel CutModel e (G (r,y))).comp (mfderiv IProd CutModel G (r,y))):=by
    rw [D₀]
    exact eg.hasMFDerivAt.comp (r,y) gd.hasMFDerivAt
  let L:=((mfderiv CutModel CutModel e (G (r,y))).comp (mfderiv IProd CutModel G (r,y))).comp
    ((0:ℝ→L[ℝ]ℝ).prod (A'.comp T))
  have held:HasMFDerivAt RModel 𝓘(ℝ,SpaceModel) (fun t:ℝ=>e (G (D t))) 0 L:=ex.comp 0 hd
  have qa:HasMFDerivAt RModel STModel q 0
      (actualAxisRepack.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ ℝ).prod L)):=
    actualAxisRepack.symm.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp 0
      ((hasFDerivAt_id (0:ℝ)).hasMFDerivAt.prodMk held)
  have q₀:q 0=x:=by change actualAxisRepack.symm (0,e (G (D 0)))=_;rw [D₀] <;> rfl
  have dU:mfderiv RModel STModel q 0 (1:ℝ)=U:=by
    rw [qa.mfderiv]
    change actualAxisRepack.symm (1,mfderiv CutModel CutModel e (G (r,y))
      (mfderiv IProd CutModel G (r,y) (0,A' ((-m)*(1:ℝ)))))=_
    rw [mul_one,show A' (-m)=(-m) • Y₀ from by
      change A' (-m)=(-m) • A' 1
      rw [←map_smul]
      simp only [smul_eq_mul,mul_one]]
    let GG:(ℝ×C)→L[ℝ]SpaceModel:=mfderiv IProd CutModel G (r,y)
    have SS:((0:ℝ),(-m) • (Y₀:C))=(-m) • ((0:ℝ),(Y₀:C)):=by ext <;> simp
    have join:GG (0,(-m) • (Y₀:C))=(-m) • GG (0,(Y₀:C)):=
      (congrArg (fun w:ℝ×C=>GG w) SS).trans (GG.map_smul (-m) (0,(Y₀:C)))
    exact congrArg (fun a:SpaceModel=>actualAxisRepack.symm (1,mfderiv CutModel CutModel e (G (r,y)) a)) join
  have point:c 0=V x:=eq.eq_of_nhds.trans (congrArg V q₀)
  have wd:MDifferentiableAt STModel STModel V (q 0):=q₀.symm ▸ vd
  have vec:velocity c 0=mfderiv STModel STModel V x U:=by
    change mfderiv RModel STModel c 0 (1:ℝ)=_
    rw [eq.mfderiv_eq (I:=RModel) (I':=STModel),mfderiv_comp 0 wd qa.mdifferentiableAt]
    let V' (p:E):E→L[ℝ]E:=mfderiv STModel STModel V p
    change V' (q 0) ((mfderiv RModel STModel q 0:ℝ→L[ℝ]E) (1:ℝ))=V' x U
    exact congrArg₂ (fun (a:E→L[ℝ]E) (w:E)=>a w) (congrArg V' q₀) dU
  have pair:actualFillingPair4 (restMassActualNativeSpacetimeTensorPull V g x) U U=
      chartB (restMassActualNativeSpacetimeTensorPull V g) x U U:=by
    rw [chartB_eval]
    unfold actualFillingPair4
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [pair,Tod3.Recovery.actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings,point,vec] <;> rfl

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_band_curve_pays_the_actual_native_time_one_tangent_in_its_same_retained_room
