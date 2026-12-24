import C30RSeatEndsTheExtremeTimeMinusDriftLineInTheTrueScaledSpacetimeWriterEvaluatesTheActualMetricOnItsLiteralMovingFourDimensionalTangentR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic Tod3.Recovery Tod4
open scoped Manifold ContDiff Matrix Topology BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

def actualOriginalExtremeDomainDilation (ε:ℝ):E→L[ℝ]E:=
 ε⁻¹ • (axisRead 0).smulRight (eAxis 0)+ε • (axisRead 1).smulRight (eAxis 1)+chargedGaussianAngleInjection.comp chargedGaussianAngleProjection

private theorem true_coords (a b:ℝ)(y:Ω):
 axisRead 0 (originalChargedNativePhaseVector (a,b,y))=a ∧ axisRead 1 (originalChargedNativePhaseVector (a,b,y))=b ∧
 chargedGaussianAngleProjection (originalChargedNativePhaseVector (a,b,y))=y:=by
 refine ⟨?_,?_,?_⟩
 · simp [originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
 · simp [originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
 · ext <;>simp [originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]

private theorem dilationRead (ε:ℝ)(z:E):
 actualOriginalExtremeDomainDilation ε z=originalChargedNativePhaseVector (ε⁻¹*(axisRead 0 z),ε*(axisRead 1 z),chargedGaussianAngleProjection z):=by
 simp only [actualOriginalExtremeDomainDilation,originalChargedNativePhaseVector,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,mul_smul]

theorem the_same_extreme_scaled_event_and_its_full_unscaled_terminal_writer_send_their_respective_time_minus_drift_vectors_to_exactly_the_same_original_physical_tangent_after_the_true_scale
 {M C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace C][ChartedSpace Ω C]
 (j:ℝ→ℝ×C→M)(Γ:C→ℝ)(Φ:C×ℝ→C)(i:C)(ε:ℝ)(hp:0<ε)(t x:ℝ)(y w:Ω):
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ ε
 let F:=originalChargedScaledCorotatingEvent j i Γ Φ 1
 let z:=originalChargedNativePhaseVector (t,x,y)
 let q:=originalChargedNativePhaseVector (t/ε,ε*x,y)
 X z=F q ∧ (MDifferentiableAt NativeSpaceTimeModel STModel X z→
 mfderiv NativeSpaceTimeModel STModel F q (originalSharpExtremeTimeMinusDriftTangent (ε*x) w)=ε • mfderiv NativeSpaceTimeModel STModel X z (originalSharpExtremeTimeMinusDriftTangent x w)):=by
 intro X F z q
 let L:=actualOriginalExtremeDomainDilation ε⁻¹
 have eq:F=X ∘ L:=by
   funext a
   have dd:L a=originalChargedNativePhaseVector (ε*(axisRead 0 a),ε⁻¹*(axisRead 1 a),chargedGaussianAngleProjection a):=by simpa only [L,inv_inv] using dilationRead ε⁻¹ a
   have co:=true_coords (ε*(axisRead 0 a)) (ε⁻¹*(axisRead 1 a)) (chargedGaussianAngleProjection a)
   have ra:ε*(ε⁻¹*(axisRead 1 a))=axisRead 1 a:=by field_simp [hp.ne']
   have ta:ε*(axisRead 0 a)/ε=axisRead 0 a:=by field_simp [hp.ne']
   simp only [X,F,Function.comp_apply,originalChargedScaledCorotatingEvent,originalLinearPhaseReading,dd,co.1,co.2.1,co.2.2,one_mul,div_one,ra,ta]
 have hit:L q=z:=by
   rw [show L q=originalChargedNativePhaseVector ((ε⁻¹)⁻¹*axisRead 0 q,ε⁻¹*axisRead 1 q,chargedGaussianAngleProjection q) from dilationRead _ _]
   have co:=true_coords (t/ε) (ε*x) y
   change originalChargedNativePhaseVector ((ε⁻¹)⁻¹*axisRead 0 q,ε⁻¹*axisRead 1 q,chargedGaussianAngleProjection q)=_
   rw [show axisRead 0 q=t/ε from co.1,show axisRead 1 q=ε*x from co.2.1,show chargedGaussianAngleProjection q=y from co.2.2,inv_inv]
   congr 2 <;>field_simp [hp.ne']
 refine ⟨by rw [eq,Function.comp_apply,hit],?_⟩
 intro md
 have atL:MDifferentiableAt NativeSpaceTimeModel STModel X (L q):=hit ▸ md
 have lin:MDifferentiableAt NativeSpaceTimeModel NativeSpaceTimeModel L q:=mdifferentiableAt_iff_differentiableAt.mpr L.differentiableAt
 have vec:L (originalSharpExtremeTimeMinusDriftTangent (ε*x) w)=ε • originalSharpExtremeTimeMinusDriftTangent x w:=by
   let B:=originalSharpExtremeTimeMinusDriftTangent (ε*x) w
   have co:=true_coords 1 0 (-(ε*x) • w)
   change L B=_
   rw [show L B=originalChargedNativePhaseVector ((ε⁻¹)⁻¹*axisRead 0 B,ε⁻¹*axisRead 1 B,chargedGaussianAngleProjection B) from dilationRead _ _]
   rw [show axisRead 0 B=1 from co.1,show axisRead 1 B=0 from co.2.1,show chargedGaussianAngleProjection B=-(ε*x) • w from co.2.2,inv_inv]
   simp only [originalSharpExtremeTimeMinusDriftTangent,originalChargedNativePhaseVector,mul_one,mul_zero,zero_smul,add_zero,one_smul,map_smul,smul_add,smul_smul]
   rw [mul_neg]
 rw [eq,mfderiv_comp q atL lin]
 let G:E→L[ℝ]E:=mfderiv NativeSpaceTimeModel STModel X (L q)
 have dL:(mfderiv NativeSpaceTimeModel NativeSpaceTimeModel L q : E→L[ℝ]E)=L:=by rw [mfderiv_eq_fderiv,L.fderiv]
 let S:E→L[ℝ]E:=mfderiv NativeSpaceTimeModel NativeSpaceTimeModel L q
 let G₁:E→L[ℝ]E:=mfderiv NativeSpaceTimeModel STModel X z
 let b:E:=originalSharpExtremeTimeMinusDriftTangent (ε*x) w
 let a:E:=originalSharpExtremeTimeMinusDriftTangent x w
 have vb:S b=ε • a:=(congrArg (fun (K:E→L[ℝ]E)=>K b) dL).trans vec
 have idG:G a=G₁ a:=by dsimp only [G,G₁];rw [hit]
 change G (S b)=ε • G₁ a
 exact (congrArg (fun v:E=>G v) vb).trans ((G.map_smul ε a).trans (congrArg (fun v:E=>ε • v) idG))

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_extreme_scaled_event_and_its_full_unscaled_terminal_writer_send_their_respective_time_minus_drift_vectors_to_exactly_the_same_original_physical_tangent_after_the_true_scale
