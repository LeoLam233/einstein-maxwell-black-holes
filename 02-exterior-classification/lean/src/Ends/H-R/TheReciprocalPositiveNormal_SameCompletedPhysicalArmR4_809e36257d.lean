import C30RSeatEndsBothOriginalNormalLegsOfTheRetainedSignedPhysicalChartAreExactlyTheDerivativesOfItsTrueTwoDimensionalFixedAngularSliceR3
import C30RSeatEndsTheSameSmoothSpacetimeObserverReadsTheMovingNormalColumnsOfTheActualCompletedArmSmoothlyOnAWholeMaterialAngularRoom
import C30RSeatEndsBothCompletedArmsOfTheTrueOriginalPartlyMissingSectionPayTheirPositiveMaterialNormalTransitionsOnEveryOverlapForAnyOriginalObserverGaugeR4
open Filter Set Function Topology
open scoped Manifold ContDiff Topology
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => (ℝ×ℝ)
local notation "Z₀" => (ℝ×(ℝ×Ω))
local notation "E₀" => SpaceTimeModel

/-- This is the scale of the *globally future*-pointing normal in either
orientation: on a reversed arm the local future vector is its other column. -/
def originalArmFutureScaleRead (H:ClassificationInput (M:=M) (S:=S))(W:(p:M)→TVec p)
    (up:Bool)(j:Z₀→M)(v:Ω):ℝ:=
  -(H.g (j (0,0,v)) (W (j (0,0,v))) (mfderiv 𝓘(ℝ,Z₀) STModel j (0,0,v) (actualSignedArmWrittenLeg up)))

private theorem sameScaleOnEveryNearbyRecentering
    (H:ClassificationInput (M:=M) (S:=S))(W:(p:M)→TVec p)(up:Bool)
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C](J:ℝ→ℝ×C→M)(κ:ℝ)(y:C)(p:M)(j:Z₀→M)
    (own:ActualPhysicalOverlapWrittenBy J κ y p j):
    let c:=chartAt Ω y
    ∀ᶠ v:C in 𝓝 y,∀(q:M)(k:Z₀→M),ActualPhysicalOverlapWrittenBy J κ v q k→
      originalArmFutureScaleRead H W up j (c v)=originalArmFutureScaleRead H W up k ((chartAt Ω v) v):=by
  classical
  intro c
  have same:=a_single_signed_writer_recovers_the_full_two_normal_derivative_of_every_other_original_writer_at_every_nearby_material_angle J κ y p j own
  obtain ⟨_,⟨O,oo,p0,reg,_⟩,_⟩:=own
  have cc:ContinuousAt (fun v:C=>(((0:ℝ),0,c v):Z₀)) y:=
    continuousAt_const.prodMk (continuousAt_const.prodMk (c.continuousAt (mem_chart_source Ω y)))
  have near:∀ᶠ v:C in 𝓝 y,((0:ℝ),0,c v)∈O:=cc.tendsto.eventually (oo.mem_nhds p0)
  filter_upwards [same,near] with v matchAt jv
  intro q k kw
  let a:=c v;let b:=chartAt Ω v v
  obtain ⟨j0,k0,columns⟩:=matchAt q k kw
  obtain ⟨_,⟨U,_,uv,ks,_⟩,_⟩:=kw
  have hj:=((the_physical_fixed_angle_normal_slice_and_the_full_signed_material_source_give_the_identical_two_original_columns j a ((reg _ jv).2.mdifferentiableAt (by decide))) up).2
  have hk:=((the_physical_fixed_angle_normal_slice_and_the_full_signed_material_source_give_the_identical_two_original_columns k b ((ks _ uv).2.mdifferentiableAt (by decide))) up).2
  have base:j (0,0,a)=k (0,0,b):=j0.trans k0.symm
  let leg:=actualSignedArmWrittenLeg up
  have d:(mfderiv 𝓘(ℝ,Z₀) STModel j (0,0,a) leg:E₀)=mfderiv 𝓘(ℝ,Z₀) STModel k (0,0,b) leg:=
    hj.symm.trans ((DFunLike.congr_fun columns (actualSignedArmNormalSlot up)).trans hk)
  exact congrArg₂ (fun (s:M)(t:E₀)=> -H.g s (W s) t) base d

/-- The physical reference observer on the compact middle gives a single
smooth positive scale on the ACTUAL open overlap. Centering a different
signed extension at each angular label does not select a new scalar function:
one fixed true writer represents the whole germ. The returned scale multiplies
the old future leg; its exact inverse multiplies the old past leg, also when
the Gaussian arm was originally written with reversed time. -/
theorem the_same_genuine_signed_material_arm_has_one_positive_smooth_transition_of_its_two_null_normal_fields_to_the_observer_normalized_original_material_fields_on_its_entire_open_overlap
    (H:ClassificationInput (M:=M) (S:=S)){C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
    (U:Set C)(uo:IsOpen U)(m:U→H.originalPhysicalSeparatedDoubleSurface)(A:(v:U)→H.ActualDoubleAxisMark (m v).val)
    (W:(p:M)→TVec p)(ws:∀p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime W p) z)
    (h:U→ℝ)(unit:∀v:U,H.g (m v).val.point (W (m v).val.point) ((A v).gaugedOutgoing (h v))= -1)
    (J:ℝ→ℝ×C→M)(κ:ℝ)(up:Bool)
    (each:∀v:U,ActualPhysicalOverlapOfTheSameCompletedWedge J κ v.val (m v).val.point)
    (reg:∀(v:U)(j:Z₀→M),ActualPhysicalOverlapWrittenBy J κ v.val (m v).val.point j→
      WrittenPositiveMaterialNormalTransition up v.val (m v) (A v) (h v) j):
    ∃s:C→ℝ,ContMDiffOn 𝓘(ℝ,Ω) RModel ∞ s U ∧ (∀v:U,0<s v.val) ∧
     ∀(v:U)(j:Z₀→M),ActualPhysicalOverlapWrittenBy J κ v.val (m v).val.point j→
       let b:=chartAt Ω v.val v.val;let p:=b.1 • eAxis 2+b.2 • eAxis 3
       let i:=j∘fun z:E₀=>(z 1,z 0,z 2,z 3);let d:=mfderiv 𝓘(ℝ,E₀) STModel i p
       s v.val=originalArmFutureScaleRead H W up j b ∧
         (d (if up then eAxis 0 else eAxis 1):E₀)=s v.val • (A v).gaugedOutgoing (h v) ∧
         (d (if up then eAxis 1 else eAxis 0):E₀)=(s v.val)⁻¹ • (A v).gaugedIncoming (h v):=by
  classical
  let jv:=fun v:U=>Classical.choose (each v)
  have own(v:U):ActualPhysicalOverlapWrittenBy J κ v.val (m v).val.point (jv v):=Classical.choose_spec (each v)
  let s:=fun y:C=>if hy:y∈U then originalArmFutureScaleRead H W up (jv ⟨y,hy⟩) ((chartAt Ω y) y) else 1
  have whole(v:U)(j:Z₀→M)(o:ActualPhysicalOverlapWrittenBy J κ v.val (m v).val.point j):
      ∀ᶠ y:C in 𝓝 v.val,s y=originalArmFutureScaleRead H W up j (chartAt Ω v.val y):=by
    filter_upwards [sameScaleOnEveryNearbyRecentering H W up J κ v.val (m v).val.point j o,uo.mem_nhds v.property] with y eq hu
    let v':U:=⟨y,hu⟩
    simpa only [s,dif_pos hu] using (eq (m v').val.point (jv v') (own v')).symm
  have smooth:ContMDiffOn 𝓘(ℝ,Ω) RModel ∞ s U:=by
    intro y hy
    let v:U:=⟨y,hy⟩;let j:=jv v;let c:=chartAt Ω y
    have sf:ContDiffAt ℝ ∞ (originalArmFutureScaleRead H W up j) (c y):=
      ((one_actual_observer_and_the_original_metric_read_a_smooth_angular_normalization_of_each_leg_of_the_same_signed_material_writer H J κ y (m v).val.point j (own v) W ws).self_of_nhds (actualSignedArmWrittenLeg up)).1
    have ca:ContMDiffAt 𝓘(ℝ,Ω) 𝓘(ℝ,Ω) ∞ c y:=(contMDiffOn_chart (I:=𝓘(ℝ,Ω)) (x:=y)).contMDiffAt (c.open_source.mem_nhds (mem_chart_source Ω y))
    have cm:ContMDiffAt 𝓘(ℝ,Ω) RModel ∞ (originalArmFutureScaleRead H W up j∘c) y:=(contMDiffAt_iff_contDiffAt.mpr sf).comp y ca
    exact (cm.congr_of_eventuallyEq (whole v j (own v))).contMDiffWithinAt
  have oriented(v:U)(j:Z₀→M)(o:ActualPhysicalOverlapWrittenBy J κ v.val (m v).val.point j):
      let b:=chartAt Ω v.val v.val;let p:=b.1 • eAxis 2+b.2 • eAxis 3
      let i:=j∘fun z:E₀=>(z 1,z 0,z 2,z 3);let d:=mfderiv 𝓘(ℝ,E₀) STModel i p
      0<s v.val ∧ (d (if up then eAxis 0 else eAxis 1):E₀)=s v.val • (A v).gaugedOutgoing (h v) ∧
        (d (if up then eAxis 1 else eAxis 0):E₀)=(s v.val)⁻¹ • (A v).gaugedIncoming (h v):=by
    intro b p i d
    obtain ⟨_,positive,first,second,_⟩:=reg v j o
    have oj:=o
    obtain ⟨j0,⟨O,_,pin,js,_⟩,_⟩:=oj
    have legs: (d (if up then eAxis 0 else eAxis 1):E₀)=mfderiv 𝓘(ℝ,Z₀) STModel j (0,0,b) (actualSignedArmWrittenLeg up):=
      ((the_physical_fixed_angle_normal_slice_and_the_full_signed_material_source_give_the_identical_two_original_columns j b ((js _ pin).2.mdifferentiableAt (by decide))) up).1
    let read:=fun (q:M)(u:E₀)=> -H.g q (W q) u
    have measure(t:ℝ):read (m v).val.point (t • (A v).gaugedOutgoing (h v))=t:=by
      let cov:E₀→L[ℝ]ℝ:=H.g (m v).val.point (W (m v).val.point)
      let u:E₀:=(A v).gaugedOutgoing (h v)
      have price:cov u= -1:=unit v
      have eq:cov (t • u)=t*(cov u):=cov.map_smul t u
      change -(cov (t • u))=t
      rw [eq,price];ring
    have cmp:s v.val=read (m v).val.point (d (if up then eAxis 0 else eAxis 1)):=
      (whole v j o).self_of_nhds.trans (congrArg₂ read j0 legs.symm)
    cases up
    · simp only [Bool.false_eq_true, ↓reduceIte] at first second cmp positive ⊢
      let r:=2*H.g (m v).val.point (d (eAxis 0)) ((A v).gaugedOutgoing (h v))
      change 0<r at positive
      change d (eAxis 0)=r • (A v).gaugedIncoming (h v) at first
      change d (eAxis 1)=r⁻¹ • (A v).gaugedOutgoing (h v) at second
      have val:s v.val=r⁻¹:=cmp.trans ((congrArg (read (m v).val.point) second).trans (measure _))
      rw [val,inv_inv];exact ⟨inv_pos.mpr positive,second,first⟩
    · simp only [↓reduceIte] at first second cmp positive ⊢
      let r:=2*H.g (m v).val.point (d (eAxis 0)) ((A v).gaugedIncoming (h v))
      change 0<r at positive
      change d (eAxis 0)=r • (A v).gaugedOutgoing (h v) at first
      change d (eAxis 1)=r⁻¹ • (A v).gaugedIncoming (h v) at second
      have val:s v.val=r:=cmp.trans ((congrArg (read (m v).val.point) first).trans (measure _))
      rw [val];exact ⟨positive,first,second⟩
  refine ⟨s,smooth,fun v=>(oriented v (jv v) (own v)).1,?_⟩
  intro v j o
  exact ⟨(whole v j o).self_of_nhds,(oriented v j o).2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_genuine_signed_material_arm_has_one_positive_smooth_transition_of_its_two_null_normal_fields_to_the_observer_normalized_original_material_fields_on_its_entire_open_overlap
