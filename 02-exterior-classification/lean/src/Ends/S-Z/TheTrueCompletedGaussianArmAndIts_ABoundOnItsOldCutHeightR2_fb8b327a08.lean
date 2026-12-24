import integration_tod3.RecoveryActualOriginalForwardMetricOnTheNativeGraphSuppliesTheHarmonicADMStaticRead
import C30RSeatEndsTheAlreadySelectedNormalExponentialOfTheRegisteredMissingArmFixesEachWholeSignedAffineCoordinateAxisAndHasAnActualSmoothTwoSidedInverseNearItsOriginalAngularMarkR2
open Set Filter Function Topology
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput WedgeEdge Tod3.RestHarmonic
noncomputable section
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]

private theorem ownFermiDerivativeAtZero
 (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(κ T:ℝ)(i:C)(D:ActualNativeGaussianFermiWriter H J κ T i):
 fderiv ℝ (D.e:E→E) (nativeArmOriginalCenter i)=ContinuousLinearMap.id ℝ E:=by
 let p:=nativeArmOriginalCenter i
 let b:=actualCornerFootPart;let n:=actualCornerTwoNormalPart
 have np:n p=0:=by simp [n,p,actualCornerTwoNormalPart,nativeArmOriginalCenter,axisRead,eAxis]
 have bp:b p=p:=by change (p-n p)=p;rw [np,sub_zero]
 let Z:E→L[ℝ]GeodesicState:=b.prod n
 have zp:Z p=(p,0):=Prod.ext bp np
 have hu:HasFDerivAt D.A.exp ((ContinuousLinearMap.fst ℝ E E)+(ContinuousLinearMap.snd ℝ E E)) (Z p):=zp.symm ▸ D.A.exp_deriv_rest
 have ch:=hu.comp p Z.hasFDerivAt
 have eq:((ContinuousLinearMap.fst ℝ E E)+(ContinuousLinearMap.snd ℝ E E)).comp Z=ContinuousLinearMap.id ℝ E:=by
   ext w : 1;change (w-n w)+n w=w;exact sub_add_cancel _ _
 rw [eq] at ch
 have r:(D.A.exp ∘ Z)=(D.e:E→E):=funext (fun z=>(D.exactFlight z).symm)
 rw [r] at ch;exact ch.fderiv

/-- In the completed coordinates the fixed writer has identity derivative
at the original material vertex, so the opposite null-coordinate velocity
has squared norm -ab, not just a formal negative determinant. Its open
continuation is evaluated by the true physical g at each exterior event. -/
theorem the_same_completed_named_arm_writes_its_actual_negative_metric_price_on_every_nearby_positive_logarithmic_velocity_in_the_fixed_normal_exponential
 (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(κ T:ℝ)(i:C)(D:ActualNativeGaussianFermiWriter H J κ T i)
 (a b:ℝ)(ap:0<a)(bp:0<b):
 let p:=nativeArmOriginalCenter i;let v:=a • eAxis 0 - b • eAxis 1
 let I:=actualArmSpacetimeRead J κ i
 ∀ᶠ z:E×E in 𝓝 (p,v),0<z.1 0→0<z.1 1→let w:=(fderiv ℝ (D.e:E→E) z.1) z.2
  let u:=mfderiv NativeSpaceTimeModel STModel I (D.e z.1) w
  I (D.e z.1)∈H.outside ∧ H.g (I (D.e z.1)) u u<0:=by
 intro p v I
 have dp:fderiv ℝ (D.e:E→E) p=ContinuousLinearMap.id ℝ E:=ownFermiDerivativeAtZero H J κ T i D
 have base:D.e p=p:=D.base
 have p0:axisRead 0 p=0:=by simp [p,nativeArmOriginalCenter,axisRead,eAxis]
 have p1:axisRead 1 p=0:=by simp [p,nativeArmOriginalCenter,axisRead,eAxis]
 have zero:chartB D.G p v v= -a*b:=by
   obtain ⟨f,h,s,eq,_,_,_⟩:=D.form
   simp only [v,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,chartB_axes,eq]
   simp [gncActualCompletedMetricMatrix,gncActualCompletedMetricValue,gncQuadrantMetricValue,gncActualCornerReadVelocity,p1,eAxis]
   <;> ring
 let A:=fun z:E×E=>(fderiv ℝ (D.e:E→E) z.1) z.2
 let Z:=fun z:E×E=>D.e z.1
 let z₀:E×E:=(p,v)
 have ez:ContDiffAt ℝ ∞ (D.e:E→E) p:=D.regular.contDiffAt (D.U.isOpen.mem_nhds D.zero)
 have ec:ContinuousAt Z z₀:=ez.continuousAt.comp (f:=Prod.fst) continuousAt_fst
 have der:ContinuousAt (fun z:E×E=>fderiv ℝ (D.e:E→E) z.1) z₀:=(ez.continuousAt_fderiv (by simp)).tendsto.comp (continuous_fst.tendsto z₀)
 have ac:ContinuousAt A z₀:=der.clm_apply continuousAt_snd
 have short(j k:Ix4):ContinuousAt (fun z:E×E=>D.G (Z z) j k) z₀:=by
   have old:Z z₀∈D.O:=by change D.e p∈D.O;rw [base];exact D.center
   exact ((D.differentiable j k).1.contDiffAt (D.O.isOpen.mem_nhds old)).continuousAt.comp (f:=Z) ec
 have coord(j:Ix4):ContinuousAt (fun z:E×E=>A z j) z₀:=(axisRead j).continuous.continuousAt.comp (f:=A) ac
 let L:=fun z:E×E=>chartB D.G (Z z) (A z) (A z)
 have price:ContinuousAt L z₀:=by
   have term(j k:Ix4):ContinuousAt (fun z:E×E=>D.G (Z z) j k*(A z j*A z k)) z₀:=(short j k).mul ((coord j).mul (coord k))
   change ContinuousAt (fun z:E×E=>chartB D.G (Z z) (A z) (A z)) z₀
   simp only [chartB_eval,Fin.sum_univ_four]
   repeat first | apply ContinuousAt.add | exact term _ _
 have l0:L z₀<0:=by
   change chartB D.G (D.e p) ((fderiv ℝ (D.e:E→E) p) v) ((fderiv ℝ (D.e:E→E) p) v)<0
   rw [dp,base];change chartB D.G p v v<0;rw [zero];exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ap) bp
 have close:∀ᶠ z:E×E in 𝓝 z₀,L z<0:=price.eventually (Iio_mem_nhds l0)
 have near:∀ᶠ z:E×E in 𝓝 z₀,z.1∈D.U:=(continuous_fst.tendsto z₀).eventually (D.U.isOpen.mem_nhds D.zero)
 filter_upwards [near,close] with z uz clean
 intro a0 b0 w u
 obtain ⟨_,outside,gram,_⟩:=(D.properties z.1 uz).2.2 a0 b0
 refine ⟨outside,?_⟩
 have vv:chartB D.G (Z z) w w=H.g (I (Z z)) u u:=by
   calc
    chartB D.G (Z z) w w=chartB (restMassActualNativeSpacetimeTensorPull I H.g) (Z z) w w:=by
     rw [chartB_eval,chartB_eval]
     change (∑j:Ix4,∑k:Ix4,D.G (D.e z.1) j k*(w j*w k))=_
     rw [gram]
    _=H.g (I (Z z)) u u:=Tod3.Recovery.actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings H.g I (Z z) w w
 exact vv ▸ clean
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_completed_named_arm_writes_its_actual_negative_metric_price_on_every_nearby_positive_logarithmic_velocity_in_the_fixed_normal_exponential
