import C30RSeatEndsTheNormalAndAngularJacobianBlocksOfTheTrueGaussianRechartRecoverItsOriginalDriftMetricElectricScalarAndMagneticAreaOnExactlyTheSameOverlapR3
import C30RSeatEndsTheOriginalChargedHorizonAtlasOfOneNormalizedDegenerateReferenceGluesItsActualMetricAndFaradayOnAllRealAngularOverlapsR2
open Set Function Filter Matrix TopologicalSpace
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]

def chargedTrueAngularAxisPoint(t:ℝ)(y:Ω):E:=t • eAxis 1+chargedGaussianAngleInjection y

theorem the_eight_original_charged_end_fields_are_an_actual_metric_one_form_two_scalars_and_one_area_form_in_all_the_same_physical_angular_charts_including_the_horizon_itself
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}
 (A:(i:C)→OriginalNativeChargedHorizonRoom H j i)(i k:C)(y:Ω)
 (hi:y∈Metric.ball (chartAt Ω i i) (A i).d)
 (sk:(chartAt Ω i).symm y∈(chartAt Ω k).source)
 (hk:chargedGaussianNativeAngularChange i k y∈Metric.ball (chartAt Ω k k) (A k).d):
 let z:=chargedTrueAngularAxisPoint 0 y
 let y':=chargedGaussianNativeAngularChange i k y
 let z':=chargedTrueAngularAxisPoint 0 y'
 let B:=fderiv ℝ (chargedGaussianNativeAngularChange i k) y
 ((A i).A.ellV z=(A k).A.ellV z' ∧ (A i).A.ψ z=(A k).A.ψ z') ∧
 (∀u,chargedTrueScreenH (A i).A z u=chargedTrueScreenH (A k).A z' (B u)) ∧
 (∀u v,chargedTrueScreenG (A i).A z u v=chargedTrueScreenG (A k).A z' (B u) (B v)) ∧
 ∀u v,(A i).A.ζ z*chargedTrueScreenArea u v=(A k).A.ζ z'*chargedTrueScreenArea (B u) (B v):=by
 intro z y' z' B
 let f:=fun (t:ℝ)=>chargedTrueAngularAxisPoint t y
 let g:=fun (t:ℝ)=>chargedTrueAngularAxisPoint t y'
 let Φ:=originalGaussianMovingArmChange 0 0 (fun (_:ℝ)(u:C)=>u) i k
 have cols(t:ℝ)(v:Ω):actualSingleNullCollarRead (chargedTrueAngularAxisPoint t v)=(t,(0,v)):=by
   ext <;> simp [chargedTrueAngularAxisPoint,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
 have basis(t:ℝ):Φ (f t)=g t:=by
   have h:=actual_material_arm_change_has_its_literal_four_columns_of_position 0 0 (fun (_:ℝ)(u:C)=>u) i k (f t)
   have a:=(cols t y);have b:=(cols t y')
   have low:((f t) 2,(f t) 3)=y:=congrArg (fun v:ℝ×(ℝ×Ω)=>v.2.2) a
   have high:((g t) 2,(g t) 3)=y':=congrArg (fun v:ℝ×(ℝ×Ω)=>v.2.2) b
   have n₀:(Φ (f t)) 0=(g t) 0:=by
     calc (Φ (f t)) 0=(f t) 0:=by simpa only [Φ,zero_mul,Real.exp_zero,one_mul] using h.1
          _=0:=congrArg (fun v:ℝ×(ℝ×Ω)=>v.2.1) a
          _=(g t) 0:=(show (g t) 0=0 from congrArg (fun v:ℝ×(ℝ×Ω)=>v.2.1) b).symm
   have n₁:(Φ (f t)) 1=(g t) 1:=by
     calc (Φ (f t)) 1=(f t) 1:=by simpa only [Φ,zero_mul,Real.exp_zero,div_one] using h.2.1
          _=t:=congrArg Prod.fst a
          _=(g t) 1:=(show (g t) 1=t from congrArg Prod.fst b).symm
   have aa:((Φ (f t)) 2,(Φ (f t)) 3)=((g t) 2,(g t) 3):=by
     rw [high];have ha:=h.2.2
     change ((Φ (f t)) 2,(Φ (f t)) 3)=chartAt Ω k ((chartAt Ω i).symm ((f t) 2,(f t) 3)) at ha
     rw [low] at ha;exact ha
   ext m;fin_cases m
   · exact n₀
   · exact n₁
   · exact congrArg Prod.fst aa
   · exact congrArg Prod.snd aa
 let cut:=min (A i).w (A k).w
 have cp:0<cut:=lt_min (A i).positive.1 (A k).positive.1
 have interior(l:C)(q:Ω)(hq:q∈Metric.ball (chartAt Ω l l) (A l).d)(t:ℝ)(hr:t∈Ioo (-(A l).w) (A l).w):
   chargedTrueAngularAxisPoint t q∈originalChargedGaussianWrittenRoom (A l).w (Metric.ball (chartAt Ω l l) (A l).d):=by
   rw [originalChargedGaussianWrittenRoom,Set.mem_preimage,cols];exact ⟨hr,mem_univ _,hq⟩
 have slot(t:ℝ)(ht:t∈Ioo 0 cut):
   ((A i).A.ellV (f t)=(A k).A.ellV (g t) ∧ (A i).A.ψ (f t)=(A k).A.ψ (g t)) ∧
   (∀u,chargedTrueScreenH (A i).A (f t) u=chargedTrueScreenH (A k).A (g t) (B u)) ∧
   (∀u v,chargedTrueScreenG (A i).A (f t) u v=chargedTrueScreenG (A k).A (g t) (B u) (B v)) ∧
   ∀u v,(A i).A.ζ (f t)*chargedTrueScreenArea u v=(A k).A.ζ (g t)*chargedTrueScreenArea (B u) (B v):=by
   have ri:=interior i y hi t ⟨(neg_lt_zero.mpr (A i).positive.1).trans ht.1,ht.2.trans_le (min_le_left _ _)⟩
   have rk:=interior k y' hk t ⟨(neg_lt_zero.mpr (A k).positive.1).trans ht.1,ht.2.trans_le (min_le_right _ _)⟩
   have θ:chargedGaussianAngleProjection (f t)=y:=congrArg (fun v:ℝ×(ℝ×Ω)=>v.2.2) (cols t y)
   have ro:axisRead 1 (f t)=t:=congrArg Prod.fst (cols t y)
   have tt:y∈(chartAt Ω i).target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall hi))
   have yz:((f t) 2,(f t) 3)=y:=θ
   have tr:originalGaussianMovingArmChange 0 0 (fun (_:ℝ)(u:C)=>u) i k (f t)=g t:=basis t
   have rr:=the_native_charged_horizon_atlas_of_one_original_counted_Gaussian_pays_both_its_own_metric_and_its_own_Faraday_change_of_variables_on_every_physical_overlap A i k (f t) ri (by rw [tr];exact rk) (by rw [yz];exact sk)
   have out:=the_actual_four_dimensional_electrovac_horizon_overlap_pays_all_five_intrinsic_angular_transformation_laws_of_its_same_eight_original_fields (A i).A (A k).A i k (f t) (by rw [ro];exact ht.1.ne') (by rw [θ];exact tt) (by rw [θ];exact sk) rr.1 rr.2
   simp only [tr,θ] at out
   exact ⟨⟨out.1,out.2.1⟩,out.2.2⟩
 have cont(l:C)(q:Ω)(hq:q∈Metric.ball (chartAt Ω l l) (A l).d)(ϕ:E→ℝ)
    (hs:ContDiffOn ℝ ∞ ϕ (originalChargedGaussianWrittenRoom (A l).δ (A l).O)):
    ContinuousAt (fun t=>ϕ (chargedTrueAngularAxisPoint t q)) 0:=by
   have op:IsOpen (originalChargedGaussianWrittenRoom (A l).δ (A l).O):=
     (isOpen_Ioo.prod (isOpen_univ.prod (A l).op)).preimage actualSingleNullCollarRead.continuous
   have δp:=lt_of_lt_of_le (A l).positive.1 (A l).width
   have inside:chargedTrueAngularAxisPoint 0 q∈originalChargedGaussianWrittenRoom (A l).δ (A l).O:=by
     rw [originalChargedGaussianWrittenRoom,Set.mem_preimage,cols];exact ⟨⟨neg_lt_zero.mpr δp,δp⟩,mem_univ _,(A l).ball (Metric.ball_subset_closedBall hq)⟩
   have path:Continuous (fun t:ℝ=>chargedTrueAngularAxisPoint t q):=(continuous_id.smul continuous_const).add continuous_const
   let line : ℝ→E:=fun t=>chargedTrueAngularAxisPoint t q
   have a : Tendsto line (𝓝 (0:ℝ)) (𝓝 (line 0)):=path.continuousAt
   have b : Tendsto ϕ (𝓝 (line 0)) (𝓝 (ϕ (line 0))):=(hs.contDiffAt (op.mem_nhds inside)).continuousAt
   change Tendsto (ϕ ∘ line) (𝓝 (0:ℝ)) (𝓝 (ϕ (line 0)))
   exact b.comp a
 have limit(a b:ℝ→ℝ)(ha:ContinuousAt a 0)(hb:ContinuousAt b 0)(eq:∀t∈Ioo (0:ℝ) cut,a t=b t):a 0=b 0:=
   tendsto_nhds_unique_of_eventuallyEq (l:=(𝓝[>] (0:ℝ))) ha.continuousWithinAt hb.continuousWithinAt (Filter.mem_of_superset (Ioo_mem_nhdsGT cp) (fun t h=>eq t h))
 have cH(l:C)(q:Ω)(hq:q∈Metric.ball (chartAt Ω l l) (A l).d)(u:Ω):
   ContinuousAt (fun t=>chargedTrueScreenH (A l).A (chargedTrueAngularAxisPoint t q) u) 0:=
   ((cont l q hq _ (A l).A.h₁C).mul_const _).add ((cont l q hq _ (A l).A.h₂C).mul_const _)
 have cG(l:C)(q:Ω)(hq:q∈Metric.ball (chartAt Ω l l) (A l).d)(u v:Ω):
   ContinuousAt (fun t=>chargedTrueScreenG (A l).A (chargedTrueAngularAxisPoint t q) u v) 0:=
   ((((cont l q hq _ (A l).A.aC).mul_const _).mul_const _).add ((cont l q hq _ (A l).A.bC).mul_const _)).add (((cont l q hq _ (A l).A.cC).mul_const _).mul_const _)
 refine ⟨⟨limit _ _ (cont i y hi _ (A i).A.ellC) (cont k y' hk _ (A k).A.ellC) (fun t h=>(slot t h).1.1),
   limit _ _ (cont i y hi _ (A i).A.ψC) (cont k y' hk _ (A k).A.ψC) (fun t h=>(slot t h).1.2)⟩,?_,?_,?_⟩
 · intro u;exact limit _ _ (cH i y hi u) (cH k y' hk (B u)) (fun t h=>(slot t h).2.1 u)
 · intro u v;exact limit _ _ (cG i y hi u v) (cG k y' hk (B u) (B v)) (fun t h=>(slot t h).2.2.1 u v)
 · intro u v;exact limit _ _ ((cont i y hi _ (A i).A.ζC).mul_const _) ((cont k y' hk _ (A k).A.ζC).mul_const _) (fun t h=>(slot t h).2.2.2 u v)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_eight_original_charged_end_fields_are_an_actual_metric_one_form_two_scalars_and_one_area_form_in_all_the_same_physical_angular_charts_including_the_horizon_itself
