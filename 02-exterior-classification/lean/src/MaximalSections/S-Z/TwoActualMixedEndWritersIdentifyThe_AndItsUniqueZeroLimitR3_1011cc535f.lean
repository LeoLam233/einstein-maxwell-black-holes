import C30RSeatEndsTheSameTrueCorotatingDilatedEventReadsBothOriginalPhysicalFourTensorsByExactlyTheComposedNativeJacobianInsideEveryRealPositiveReceivingRoomR3
import C30RSeatEndsTheTrueCompleteAngularBodyMakesOneFiniteRindlerCoverWithOneActualWidthAndUniformCurvatureAndSharpTwoFieldOrdersForAllOfItsPresentAndOmittedCorners
import C30RSeatEndsTheSmoothAngularMotionInAnArbitraryContinuousReceivingChartOfBothRindlerAxesIsAlreadyReadOnOneTruePositiveOrbitBeforeTakingAnyDerivativeAtThePossiblyMissingCornerR2
import C30RTod5TheFourTrueWrittenAngularMetricCoefficientsGiveSmoothnessOfTheEntireNativeBilinearCapScreenR4

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open C30RSeatEnds Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "P₂" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

private def c30rTod5MixedScreenLift : Ω→L[ℝ]E :=
 (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (eAxis 2)
   +(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (eAxis 3)

private theorem c30rTod5MixedScreenLift_apply (v:Ω):
    c30rTod5MixedScreenLift v=originalErnstAngularCoordinateLift 0 0 v:=by
  change v.1 • eAxis 2+v.2 • eAxis 3=_
  simp only [originalErnstAngularCoordinateLift,zero_smul,zero_add]

private def c30rTod5MixedKeepingBothNormalAxes (σ:Ω→Ω) (x:E):E:=
  originalErnstAngularCoordinateLift (x 0) (x 1) (σ (x 2,x 3))

private theorem c30rTod5_mixed_angular_rechart_keeps_its_two_normal_columns_and_differentiates_only_the_actual_tangent_angle
    (σ:Ω→Ω)(x:E)(D:DifferentiableAt ℝ σ (x 2,x 3)):
    DifferentiableAt ℝ (c30rTod5MixedKeepingBothNormalAxes σ) x ∧
    ∀u:Ω,fderiv ℝ (c30rTod5MixedKeepingBothNormalAxes σ) x (c30rTod5MixedScreenLift u)=
      c30rTod5MixedScreenLift (fderiv ℝ σ (x 2,x 3) u):=by
  let N:E→L[ℝ]E:=(axisRead 0).smulRight (eAxis 0)+(axisRead 1).smulRight (eAxis 1)
  let L:E→L[ℝ]Ω:=(axisRead 2).prod (axisRead 3)
  have defEq:c30rTod5MixedKeepingBothNormalAxes σ=(fun p=>N p+c30rTod5MixedScreenLift (σ (L p))):=by
    funext p
    change p 0 • eAxis 0+p 1 • eAxis 1+(σ (p 2,p 3)).1 • eAxis 2+(σ (p 2,p 3)).2 • eAxis 3=
      (p 0 • eAxis 0+p 1 • eAxis 1)+((σ (p 2,p 3)).1 • eAxis 2+(σ (p 2,p 3)).2 • eAxis 3)
    rw [add_assoc (p 0 • eAxis 0+p 1 • eAxis 1)]
  have ht:HasFDerivAt (c30rTod5MixedKeepingBothNormalAxes σ)
    (N+c30rTod5MixedScreenLift.comp ((fderiv ℝ σ (L x)).comp L)) x:=by
    rw [defEq]
    exact N.hasFDerivAt.add (c30rTod5MixedScreenLift.hasFDerivAt.comp x (D.hasFDerivAt.comp x L.hasFDerivAt))
  refine ⟨ht.differentiableAt,?_⟩
  intro u
  rw [ht.fderiv]
  have zN:N (c30rTod5MixedScreenLift u)=0:=by
    simp [N,c30rTod5MixedScreenLift,axisRead,eAxis]
  have zL:L (c30rTod5MixedScreenLift u)=u:=by
    rcases u with ⟨a,b⟩
    simp [L,c30rTod5MixedScreenLift,axisRead,eAxis]
  change N (c30rTod5MixedScreenLift u)+c30rTod5MixedScreenLift
    ((fderiv ℝ σ (x 2,x 3)) (L (c30rTod5MixedScreenLift u)))=_
  rw [zN,zero_add,zL]

private theorem c30rTod5_the_written_coframe_scalar_is_smooth_when_every_literal_metric_slot_is_smooth
    (g:Cov2)(O:Set E)(smooth:∀i j,ContDiffOn ℝ ∞ (fun p=>g p i j) O)(u v:E):
    ContDiffOn ℝ ∞ (fun p=>chartB g p u v) O:=by
  have eq:(fun p=>chartB g p u v)=(fun p:E=>∑i:Ix4,v i*(∑j:Ix4,u j*g p j i)):=by
    funext p
    conv_lhs => rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,chartB_axes,smul_eq_mul,mul_assoc]
  rw [eq]
  exact ContDiffOn.sum (fun i _=>contDiffOn_const.mul (ContDiffOn.sum (fun j _=>contDiffOn_const.mul (smooth j i))))

/-- Both auxiliary completed coordinate descriptions ultimately read the
one original positive physical writing map. Rechart the actual metric
while both normal coordinates are strictly positive, then identify the
angular limits by uniqueness. In particular the Gram at a virtual corner
is derived without introducing a spurious spacetime point. -/
theorem c30rTod5_two_actual_mixed_rindler_charts_have_the_same_intrinsic_angular_gram_at_each_actual_shared_label
    (H:ClassificationInput (M:=M) (S:=S)){C:Type*}[TopologicalSpace C]
    (G:Ω×C→M)(κ:ℝ){i j:C}
    (A:OriginalCountedPhysicalRindlerPatch H G κ i)
    (B:OriginalCountedPhysicalRindlerPatch H G κ j)
    (y:C)(ya:y∈A.near)(yb:y∈B.near)
    (diff:DifferentiableAt ℝ (B.θ∘A.θ.symm:Ω→Ω) (A.θ y)):
    ∀u v:Ω,
    let σ:=B.θ∘A.θ.symm
    let D:=fderiv ℝ σ (A.θ y)
    chartB B.g (c30rTod5MixedScreenLift (B.θ y)) (c30rTod5MixedScreenLift (D u)) (c30rTod5MixedScreenLift (D v))=
      chartB A.g (c30rTod5MixedScreenLift (A.θ y)) (c30rTod5MixedScreenLift u) (c30rTod5MixedScreenLift v):=by
  intro u v σ D
  let a:=A.θ y
  let b:=B.θ y
  let a₀:=c30rTod5MixedScreenLift a
  let b₀:=c30rTod5MixedScreenLift b
  let U:=c30rTod5MixedScreenLift u
  let V:=c30rTod5MixedScreenLift v
  let U':=c30rTod5MixedScreenLift (D u)
  let V':=c30rTod5MixedScreenLift (D v)
  let I(r:ℝ):E:=originalErnstAngularCoordinateLift r r a
  let J(r:ℝ):E:=originalErnstAngularCoordinateLift r r b
  let F:=c30rTod5MixedKeepingBothNormalAxes σ
  have ax(r:ℝ)(z:Ω):
      originalErnstAngularCoordinateLift r r z=r • (eAxis 0+eAxis 1)+c30rTod5MixedScreenLift z:=by
    rw [c30rTod5MixedScreenLift_apply]
    simp [originalErnstAngularCoordinateLift,smul_add,add_assoc]
  have split (r:ℝ)(z:Ω):
      let p:=originalErnstAngularCoordinateLift r r z
      (p 0,p 1)=(r,r) ∧ (p 2,p 3)=z:=by
    intro p
    rcases z with ⟨l,k⟩
    simp [p,originalErnstAngularCoordinateLift,axisRead,eAxis]
  have aU:c30rTod5LiftArmScreen a∈A.U:=A.foot y ya
  have bU:c30rTod5LiftArmScreen b∈B.U:=B.foot y yb
  have foot (v:Ω):c30rTod5LiftArmScreen v=c30rTod5MixedScreenLift v:=by
    change _=v.1 • eAxis 2+v.2 • eAxis 3
    rfl
  have Iin(r:ℝ)(h:r∈Icc (0:ℝ) A.ζ):I r∈A.O:=by
    rw [show I r=originalErnstAngularCoordinateLift r r a from rfl,ax,←foot,add_comm]
    exact A.inside _ aU r h
  have Jin(r:ℝ)(h:r∈Icc (0:ℝ) B.ζ):J r∈B.O:=by
    rw [show J r=originalErnstAngularCoordinateLift r r b from rfl,ax,←foot,add_comm]
    exact B.inside _ bU r h
  have rF(r:ℝ):F (I r)=J r:=by
    have p₀:((I r) 0,(I r) 1)=(r,r):=(split r a).1
    have p₂:((I r) 2,(I r) 3)=a:=(split r a).2
    change originalErnstAngularCoordinateLift ((I r) 0) ((I r) 1) (σ ((I r) 2,(I r) 3))=_
    have e₀:(I r) 0=r:=congrArg Prod.fst p₀
    have e₁:(I r) 1=r:=congrArg Prod.snd p₀
    rw [e₀,e₁,p₂]
    exact congrArg (originalErnstAngularCoordinateLift r r) (congrArg B.θ (A.θ.left_inv (A.use ya)))
  have r0:0<min A.ζ B.ζ:=lt_min A.positive B.positive
  have data(r:ℝ)(hr:r∈Ioo (0:ℝ) (min A.ζ B.ζ)):
      chartB A.g (I r) U V=chartB B.g (J r) U' V':=by
    let p:=I r
    have ap:p∈A.O:=Iin r ⟨hr.1.le,hr.2.le.trans (min_le_left _ _)⟩
    have bp:F p∈B.O:=(rF r).symm ▸ Jin r ⟨hr.1.le,hr.2.le.trans (min_le_right _ _)⟩
    have pr₀:p 0=r:=(congrArg Prod.fst (split r a).1)
    have pr₁:p 1=r:=(congrArg Prod.snd (split r a).1)
    have py:(p 2,p 3)=a:=(split r a).2
    have df:=c30rTod5_mixed_angular_rechart_keeps_its_two_normal_columns_and_differentiates_only_the_actual_tangent_angle σ p (py.symm ▸ diff)
    have pD:(A.θ.symm (p 2,p 3))∈A.near∩B.near:=by rw [py,A.θ.left_inv (A.use ya)];exact ⟨ya,yb⟩
    have aT:(p 2,p 3)∈A.θ.target:=py.symm ▸ A.θ.map_source (A.use ya)
    have cP:Continuous (fun w:E=>(w 2,w 3)):=((axisRead 2).continuous).prodMk (axisRead 3).continuous
    have ca:ContinuousAt (fun w:E=>(w 2,w 3)) p:=cP.continuousAt
    have cb:ContinuousAt (A.θ.symm:Ω→C) ((p 2,p 3):Ω):=A.θ.continuousAt_symm aT
    have cc:ContinuousAt (fun w:E=>A.θ.symm (w 2,w 3)) p:=by
      change Tendsto (fun w:E=>A.θ.symm (w 2,w 3)) (𝓝 p) (𝓝 (A.θ.symm (p 2,p 3)))
      exact cb.tendsto.comp ca.tendsto
    have m:∀ᶠ w:E in 𝓝 p,w∈A.O ∧ F w∈B.O ∧ (w 2,w 3)∈A.θ.target ∧ A.θ.symm (w 2,w 3)∈A.near∩B.near ∧ 0<w 0 ∧ 0<w 1:=by
      filter_upwards [A.O.isOpen.eventually_mem ap,df.1.continuousAt.eventually (B.O.isOpen.eventually_mem bp),
        cP.continuousAt.eventually (A.θ.open_target.eventually_mem aT),
        cc.eventually ((A.open_near.inter B.open_near).eventually_mem pD),
        (isOpen_lt continuous_const (axisRead 0).continuous).eventually_mem (pr₀.symm ▸ hr.1),
        (isOpen_lt continuous_const (axisRead 1).continuous).eventually_mem (pr₁.symm ▸ hr.1)] with w wa wb wt ws w0 w1
      exact ⟨wa,wb,wt,ws,w0,w1⟩
    have both(w:E):let x:=F w;(x 0,x 1)=((w 0,w 1):Ω) ∧ (x 2,x 3)=σ (w 2,w 3):=by
      intro x
      simp [x,F,c30rTod5MixedKeepingBothNormalAxes,originalErnstAngularCoordinateLift,axisRead,eAxis]
    have ax₀(w:E):(F w) 0=w 0:=congrArg Prod.fst (both w).1
    have ax₁(w:E):(F w) 1=w 1:=congrArg Prod.snd (both w).1
    have f0:0<(F p) 0:=by rw [ax₀,pr₀];exact hr.1
    have f1:0<(F p) 1:=by rw [ax₁,pr₁];exact hr.1
    obtain ⟨_,_,_,rawA,_⟩:=A.positive_room p ap (pr₀.symm ▸ hr.1) (pr₁.symm ▸ hr.1)
    obtain ⟨reg,_,_,rawB,_⟩:=B.positive_room (F p) bp f0 f1
    obtain ⟨_,_,_,sm,_⟩:=
      a_full_rank_actual_fermi_coordinate_writer_gives_a_smooth_ambient_inverse_of_the_same_physical_map_at_its_actual_source B.X (F p) reg
    have eq:A.X=ᶠ[𝓝 p](B.X∘F):=by
      filter_upwards [m] with w ⟨wa,wb,wt,⟨_,wb'⟩,w0,w1⟩
      have h0:0<(F w) 0:=by rw [ax₀];exact w0
      have h1:0<(F w) 1:=by rw [ax₁];exact w1
      have L: B.θ.symm ((F w) 2,(F w) 3)=A.θ.symm (w 2,w 3):=by
        rw [(both w).2]
        exact B.θ.left_inv (B.use wb')
      change A.X w=B.X (F w)
      rw [(A.positive_room w wa w0 w1).2.2.1,(B.positive_room (F w) wb h0 h1).2.2.1,L,(both w).1]
    have gt:=the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut B.X A.X H.g F p df.1 (sm.mdifferentiableAt (by simp)) eq
    have Araw:A.g p=actualCoordinatePull F (restMassActualNativeSpacetimeTensorPull B.X H.g) p:=rawA.trans gt
    have ee:chartB A.g p U V=chartB (actualCoordinatePull F (restMassActualNativeSpacetimeTensorPull B.X H.g)) p U V:=by
      exact congrArg (fun Gᵢ:Matrix Ix4 Ix4 ℝ=>chartB (fun _=>Gᵢ) p U V) Araw
    have ee':chartB (restMassActualNativeSpacetimeTensorPull B.X H.g) (F p) U' V'=chartB B.g (F p) U' V':=
      congrArg (fun Gᵢ:Matrix Ix4 Ix4 ℝ=>chartB (fun _=>Gᵢ) (F p) U' V') rawB.symm
    let g:=restMassActualNativeSpacetimeTensorPull B.X H.g
    have read(w z:E):chartB (actualCoordinatePull F g) p w z=
        chartB g (F p) (fderiv ℝ F p w) (fderiv ℝ F p z):=by
      rw [←sum_smul_eAxis w,←sum_smul_eAxis z]
      simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,chartB_axes,actual_coordinatePull_chartB F _ p df.1]
    change chartB A.g p U V=chartB B.g (J r) U' V'
    rw [ee,read,show fderiv ℝ F p U=U' from (df.2 u).trans (by rw [py]),
      show fderiv ℝ F p V=V' from (df.2 v).trans (by rw [py]),ee',rF]
  have aI:I 0=a₀:=by rw [show I 0=originalErnstAngularCoordinateLift 0 0 a from rfl,←c30rTod5MixedScreenLift_apply]
  have bJ:J 0=b₀:=by rw [show J 0=originalErnstAngularCoordinateLift 0 0 b from rfl,←c30rTod5MixedScreenLift_apply]
  have Icont:Continuous I:=by
    change Continuous (fun r:ℝ=>originalErnstAngularCoordinateLift r r a)
    simp only [ax]
    exact (continuous_id.smul continuous_const).add continuous_const
  have Jcont:Continuous J:=by
    change Continuous (fun r:ℝ=>originalErnstAngularCoordinateLift r r b)
    simp only [ax]
    exact (continuous_id.smul continuous_const).add continuous_const
  let f(r:ℝ):ℝ:=chartB A.g (I r) U V
  let h(r:ℝ):ℝ:=chartB B.g (J r) U' V'
  have fo:ContinuousAt f 0:=
    ((c30rTod5_the_written_coframe_scalar_is_smooth_when_every_literal_metric_slot_is_smooth A.g A.O
      (fun k l=>(A.smooth k l).1) U V).contDiffAt
      (A.O.isOpen.mem_nhds (Iin 0 ⟨le_rfl,A.positive.le⟩))).continuousAt.comp Icont.continuousAt
  have ho:ContinuousAt h 0:=
    ((c30rTod5_the_written_coframe_scalar_is_smooth_when_every_literal_metric_slot_is_smooth B.g B.O
      (fun k l=>(B.smooth k l).1) U' V').contDiffAt
      (B.O.isOpen.mem_nhds (Jin 0 ⟨le_rfl,B.positive.le⟩))).continuousAt.comp Jcont.continuousAt
  have near:Ioo (0:ℝ) (min A.ζ B.ζ)∈𝓝[>] (0:ℝ):=inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds r0)
  have eq:Filter.EventuallyEq (nhdsWithin (0:ℝ) (Ioi 0)) f h:=by
    filter_upwards [near] with r R
    exact data r R
  have hLim:Tendsto h (nhdsWithin (0:ℝ) (Ioi 0)) (𝓝 (h 0)):=ho.tendsto.mono_left nhdsWithin_le_nhds
  have fLim:= hLim.congr' eq.symm
  have ans:f 0=h 0:=tendsto_nhds_unique (fo.tendsto.mono_left nhdsWithin_le_nhds) fLim
  exact (congrArg (fun p:E=>chartB B.g p U' V') bJ).symm.trans (ans.symm.trans (congrArg (fun p:E=>chartB A.g p U V) aI))
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_two_actual_mixed_rindler_charts_have_the_same_intrinsic_angular_gram_at_each_actual_shared_label
