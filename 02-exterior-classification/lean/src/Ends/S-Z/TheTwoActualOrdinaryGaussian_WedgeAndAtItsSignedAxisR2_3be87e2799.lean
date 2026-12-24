import C30RSeatEndsTheEntireCanonicalSharpCornerTensorInEveryActualMixedReceivingRoomIsTransportedByTheFullNormalAndAngularJacobianFromTheRoomOfItsSharedPhysicalMarkR6
import C30RSeatEndsTheOrdinaryNormalizedMaterialGaussianOfEveryActuallyCountedPositiveGravityEndPaysItsWholeSignedSharpFamilyWithAllRindlerOrdersInItsOriginalAngularRoomsR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V" => (ℝ×ℝ×Ω)
local notation "C₄" => c30rTod5CanonicalTravelSlots
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C]

private theorem dChange(f:Ω→Ω)(p:E)(h:DifferentiableAt ℝ f (p 2,p 3)):
    DifferentiableAt ℝ (actualMixedBothNormalAngularChange f) p ∧
    ∀v:E,fderiv ℝ (actualMixedBothNormalAngularChange f) p v=
      actualMixedBothNormalAngularColumn (fderiv ℝ f (p 2,p 3)) v:=by
  let π:E→L[ℝ]Ω:=(axisRead 2).prod (axisRead 3)
  let D:=fderiv ℝ f (π p)
  let J:E→L[ℝ]V:=(axisRead 0).prod ((axisRead 1).prod (D.comp π))
  have e:HasFDerivAt (actualMixedBothNormalAngularChange f) ((c30rTod5CanonicalTravelSlots.symm:V→L[ℝ]E).comp J) p:=
    c30rTod5CanonicalTravelSlots.symm.hasFDerivAt.comp p ((axisRead 0).hasFDerivAt.prodMk ((axisRead 1).hasFDerivAt.prodMk (h.hasFDerivAt.comp p π.hasFDerivAt)))
  exact ⟨e.differentiableAt,fun v=>congrArg (fun L:E→L[ℝ]E=>L v) e.fderiv⟩

private theorem contB (g:Cov2)(z:E)(hs:∀i j,ContinuousAt (fun x=>g x i j) z)(u v:E):
    ContinuousAt (fun x=>chartB g x u v) z:=by
  have eq:(fun x=>chartB g x u v)=(fun x:E=>∑i:Ix4,v i*(∑j:Ix4,u j*g x j i)):=by
    funext x
    conv_lhs=>rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,chartB_axes,smul_eq_mul,mul_assoc]
  rw [eq]
  have addUp(S:Finset Ix4)(F:Ix4→E→ℝ)(hb:∀i∈S,ContinuousAt (F i) z):
      ContinuousAt (fun x=>∑ i∈S,F i x) z:=by
    classical
    induction S using Finset.induction with
    | empty=>simp [continuousAt_const]
    | @insert i S h ih=>
      simp only [Finset.sum_insert h]
      exact (hb i (Finset.mem_insert_self _ _)).add (ih (fun j hj=>hb j (Finset.mem_insert_of_mem hj)))
  exact addUp Finset.univ (fun (i:Ix4) (x:E)=>v i*(∑j:Ix4,u j*g x j i)) (fun i _=>
    (show ContinuousAt (fun _:E=>v i) z from continuousAt_const).mul
      (addUp Finset.univ (fun (j:Ix4) (x:E)=>u j*g x j i)
        (fun j _=>(show ContinuousAt (fun _:E=>u j) z from continuousAt_const).mul (hs j i))))

private theorem pairInPositiveRoom
 (H:ClassificationInput (M:=M) (S:=S))(J₀:ℝ→ℝ×C→M)(κ T₀:ℝ){i j:C}
 (A:ActualNativeGaussianFermiWriter H J₀ κ T₀ i)(B:ActualNativeGaussianFermiWriter H J₀ κ T₀ j)
 (F:MetricField M)(y:C)(ay:y∈(chartAt Ω i).source)(by':y∈(chartAt Ω j).source)
 (df:DifferentiableAt ℝ ((chartAt Ω j)∘(chartAt Ω i).symm) ((chartAt Ω i) y))(r:ℝ)(rp:0<r):
 let a:=(chartAt Ω i) y
 let b:=(chartAt Ω j) y
 let p:=c30rTod5CanonicalTravelSlots.symm (r,r,a)
 let q:=c30rTod5CanonicalTravelSlots.symm (r,r,b)
 let D:=fderiv ℝ ((chartAt Ω j)∘(chartAt Ω i).symm) a
 p∈A.O→q∈B.O→∀u v:E,
 chartB (restMassActualNativeSpacetimeTensorPull (actualArmSpacetimeRead J₀ κ i) F) p u v=
 chartB (restMassActualNativeSpacetimeTensorPull (actualArmSpacetimeRead J₀ κ j) F) q (actualMixedBothNormalAngularColumn D u) (actualMixedBothNormalAngularColumn D v):=by
  intro a b p q D ap bq u v
  let f:=(chartAt Ω j)∘(chartAt Ω i).symm
  let h:=actualMixedBothNormalAngularChange f
  have e:h p=q:=by
    change c30rTod5CanonicalTravelSlots.symm (r,r,(chartAt Ω j) ((chartAt Ω i).symm ((chartAt Ω i) y)))=q
    rw [(chartAt Ω i).left_inv ay]
  have dh:=dChange f p df
  have jy:ContinuousAt (fun x:E=>(chartAt Ω i).symm (x 2,x 3)) p:=
    ((chartAt Ω i).continuousAt_symm ((chartAt Ω i).map_source ay)).comp (f:=fun z:E=>(z 2,z 3)) ((axisRead 2).continuous.prodMk (axisRead 3).continuous).continuousAt
  have hb : h p∈B.O:=by rw [e];exact bq
  have hA:∀ᶠ x in 𝓝 p,x∈A.O ∧ h x∈B.O ∧ (chartAt Ω i).symm (x 2,x 3)∈(chartAt Ω j).source ∧ 0<x 0 ∧ 0<x 1:=by
    have s:(chartAt Ω j).source∈𝓝 ((chartAt Ω i).symm (p 2,p 3)):=by change (chartAt Ω j).source∈𝓝 ((chartAt Ω i).symm ((chartAt Ω i) y));rw [(chartAt Ω i).left_inv ay];exact (chartAt Ω j).open_source.mem_nhds by'
    filter_upwards [A.O.isOpen.mem_nhds ap,dh.1.continuousAt (B.O.isOpen.mem_nhds hb),jy s,
      (axisRead 0).continuous.continuousAt (lt_mem_nhds rp),(axisRead 1).continuous.continuousAt (lt_mem_nhds rp)] with x ax bx xx x0 x1
    exact ⟨ax,bx,xx,x0,x1⟩
  have same:(actualArmSpacetimeRead J₀ κ i)=ᶠ[𝓝 p]((actualArmSpacetimeRead J₀ κ j)∘h):=by
    filter_upwards [hA] with x ⟨ax,bx,xy,x0,x1⟩
    change J₀ _ (_, (chartAt Ω i).symm (x 2,x 3))=J₀ _ (_, (chartAt Ω j).symm ((chartAt Ω j) ((chartAt Ω i).symm (x 2,x 3))))
    rw [(chartAt Ω j).left_inv xy]
    rfl
  have xs:=((B.raw (h p) hb rp rp).1).1.mdifferentiableAt (by simp)
  have pull:=the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut
    (actualArmSpacetimeRead J₀ κ j) (actualArmSpacetimeRead J₀ κ i) F h p dh.1 xs same
  have w:=congrArg (fun m:Matrix Ix4 Ix4 ℝ=>chartB (fun _=>m) p u v) pull
  let g:=restMassActualNativeSpacetimeTensorPull (actualArmSpacetimeRead J₀ κ j) F
  have read(u v:E):chartB (actualCoordinatePull h g) p u v=chartB g (h p) (fderiv ℝ h p u) (fderiv ℝ h p v):=by
    rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,chartB_axes,actual_coordinatePull_chartB h _ p dh.1]
  exact w.trans (by rw [show chartB (fun _=>actualCoordinatePull h g p) p u v=chartB (actualCoordinatePull h g) p u v from rfl,read,e,dh.2,dh.2];rfl)

theorem the_original_canonical_four_tensor_on_two_ordinary_Gaussian_material_charts_recharts_at_every_true_joint_angular_foot_by_the_actual_two_normal_and_two_angular_columns
 (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
 (J₀:ℝ→ℝ×C→M)(κ T₀:ℝ){i j:C}
 (A:ActualNativeGaussianFermiWriter H J₀ κ T₀ i)(B:ActualNativeGaussianFermiWriter H J₀ κ T₀ j)
 (R:OriginalCountedSignedSharpOrdinaryRoom Q adm A)(T:OriginalCountedSignedSharpOrdinaryRoom Q adm B)
 (y:C)(ay:y∈R.near)(by':y∈T.near)(df:DifferentiableAt ℝ ((chartAt Ω j)∘(chartAt Ω i).symm) ((chartAt Ω i) y))(s:ℝ)(hs:s∈Icc (0:ℝ) 1)
 (u v:E):
 let D:=fderiv ℝ ((chartAt Ω j)∘(chartAt Ω i).symm) ((chartAt Ω i) y)
 chartB (R.g s) (c30rTod5LiftArmScreen ((chartAt Ω i) y)) u v=
 chartB (T.g s) (c30rTod5LiftArmScreen ((chartAt Ω j) y)) (actualMixedBothNormalAngularColumn D u) (actualMixedBothNormalAngularColumn D v):=by
  intro D
  let U:=actualMixedBothNormalAngularColumn D u
  let V':=actualMixedBothNormalAngularColumn D v
  let p:ℝ→E:=fun r=>c30rTod5CanonicalTravelSlots.symm (r,r,(chartAt Ω i) y)
  let q:ℝ→E:=fun r=>c30rTod5CanonicalTravelSlots.symm (r,r,(chartAt Ω j) y)
  have foot(b:Ω):c30rTod5CanonicalTravelSlots.symm (0,0,b)=c30rTod5LiftArmScreen b:=by
    ext i
    fin_cases i <;> simp [c30rTod5CanonicalTravelSlots,c30rTod5LiftArmScreen,eAxis]
  have ap:p 0∈R.O:=by
    rw [show p 0=c30rTod5LiftArmScreen ((chartAt Ω i) y) from foot _]
    simpa using R.inside _ (R.cast_foot y ay) 0 ⟨le_rfl,R.pos.le⟩
  have bq:q 0∈T.O:=by
    rw [show q 0=c30rTod5LiftArmScreen ((chartAt Ω j) y) from foot _]
    simpa using T.inside _ (T.cast_foot y by') 0 ⟨le_rfl,T.pos.le⟩
  have pc:Continuous p:=c30rTod5CanonicalTravelSlots.symm.continuous.comp (continuous_id.prodMk (continuous_id.prodMk continuous_const))
  have qc:Continuous q:=c30rTod5CanonicalTravelSlots.symm.continuous.comp (continuous_id.prodMk (continuous_id.prodMk continuous_const))
  have sc(A':ℝ→Cov2)(z:E)(dx:∀a b,ContDiffAt ℝ ∞ (fun t:ℝ×E=>A' t.1 t.2 a b) (s,z))(u' v':E):
      ContinuousAt (fun x:E=>chartB (A' s) x u' v') z:=by
    apply contB
    intro a b
    exact (dx a b).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
  have rlim:Tendsto (fun r=>chartB (R.g s) (p r) u v) (𝓝[>] (0:ℝ)) (𝓝 (chartB (R.g s) (p 0) u v)):=
    ((sc R.g (p 0) (R.signed s hs _ ap) u v).comp pc.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have tlim:Tendsto (fun r=>chartB (T.g s) (q r) U V') (𝓝[>] (0:ℝ)) (𝓝 (chartB (T.g s) (q 0) U V')):=
    ((sc T.g (q 0) (T.signed s hs _ bq) U V').comp qc.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have pos:∀ᶠ r in 𝓝[>] (0:ℝ),chartB (R.g s) (p r) u v=chartB (T.g s) (q r) U V':=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (pc.continuousAt (R.O.isOpen.mem_nhds ap)),
      mem_nhdsWithin_of_mem_nhds (qc.continuousAt (T.O.isOpen.mem_nhds bq))] with r rr rO tO
    have rp:0<r:=rr
    have eq:=pairInPositiveRoom H J₀ κ T₀ A B (c30rGlobalSharpTensor Q s) y (R.chart ay) (T.chart by') df r rp (R.domain rO) (T.domain tO) u v
    exact (congrArg (fun m:Matrix Ix4 Ix4 ℝ=>chartB (fun _=>m) (p r) u v) (R.physical s hs _ rO rp rp)).trans
      (eq.trans (congrArg (fun m:Matrix Ix4 Ix4 ℝ=>chartB (fun _=>m) (q r) U V') (T.physical s hs _ tO rp rp).symm))
  have E₀:=tendsto_nhds_unique rlim (tlim.congr' (Filter.EventuallyEq.symm pos))
  simpa only [p,q,foot] using E₀

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_canonical_four_tensor_on_two_ordinary_Gaussian_material_charts_recharts_at_every_true_joint_angular_foot_by_the_actual_two_normal_and_two_angular_columns
