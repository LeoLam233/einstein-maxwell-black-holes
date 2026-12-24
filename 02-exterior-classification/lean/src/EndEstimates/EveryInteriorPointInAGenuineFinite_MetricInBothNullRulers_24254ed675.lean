import C30RTod6EveryFiniteJetOfTheSameTrueOriginalPhysicalRindlerBlowupIsUniformOnItsWholeCompactAngularAndSpacetimeWindow

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford
open TopologicalSpace
open scoped BigOperators Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
def c30rTod6TrueRindlerAffineScale (r:ℝ):E→L[ℝ]E:=
 r • ContinuousLinearMap.id ℝ E+(1-r) • ((axisRead 0).smulRight (eAxis 0))
def c30rTod6TrueRindlerAffineRecenter (r:ℝ)(b:Ω)(z:E):E:=
 c30rTod5LiftArmScreen b+c30rTod6TrueRindlerAffineScale r z
def c30rTod6TrueRindlerRecenterSlot (r:ℝ)(i:Ix4):ℝ:=if i=0 then 1 else r

theorem c30rTod6_the_true_affine_change_of_rindler_center_leaves_the_original_time_slot_fixed_and_affinely_rescales_only_its_three_spatial_slots
 (r:ℝ)(b:Ω)(z:E):
 let T:=c30rTod6TrueRindlerAffineRecenter r b
 axisRead 0 (T z)=axisRead 0 z ∧ axisRead 1 (T z)=r*axisRead 1 z ∧
 axisRead 2 (T z)=b.1+r*axisRead 2 z ∧ axisRead 3 (T z)=b.2+r*axisRead 3 z:=by
 intro T
 refine ⟨?_,?_,?_,?_⟩ <;>
 simp [T,c30rTod6TrueRindlerAffineRecenter,c30rTod6TrueRindlerAffineScale,c30rTod5LiftArmScreen,
      ContinuousLinearMap.smulRight_apply,eAxis,axisRead] <;> ring

theorem c30rTod6_the_same_original_blowup_map_with_shifted_angular_origin_and_interior_radius_is_its_affine_recenter
 (μ ν κ ε r:ℝ)(a b:Ω)(z:E):
 let f:=fun (t:ℝ)(c:Ω)(w:E)=>c30rTod5LiftArmScreen c+t • actualTwoRatioRindlerShape μ ν κ w
 let T:=c30rTod6TrueRindlerAffineRecenter r b
 f (ε*r) (a+ε • b) z=f ε a (T z):=by
 intro f T
 obtain ⟨t0,t1,t2,t3⟩:=c30rTod6_the_true_affine_change_of_rindler_center_leaves_the_original_time_slot_fixed_and_affinely_rescales_only_its_three_spatial_slots r b z
 change c30rTod5LiftArmScreen (a+ε • b)+(ε*r) • actualTwoRatioRindlerShape μ ν κ z
  =c30rTod5LiftArmScreen a+ε • actualTwoRatioRindlerShape μ ν κ (c30rTod6TrueRindlerAffineRecenter r b z)
 simp only [actualTwoRatioRindlerShape,t0,t1,t2,t3,c30rTod5LiftArmScreen]
 apply PiLp.ext;intro i;fin_cases i <;> simp [eAxis,axisRead] <;> ring

private theorem tod6_true_recenter_derivative (r:ℝ)(b:Ω)(z:E):
 HasFDerivAt (c30rTod6TrueRindlerAffineRecenter r b) (c30rTod6TrueRindlerAffineScale r) z:=by
 exact (c30rTod6TrueRindlerAffineScale r).hasFDerivAt.const_add (c30rTod5LiftArmScreen b)

private theorem tod6_true_recenter_column (r:ℝ)(i:Ix4):
 c30rTod6TrueRindlerAffineScale r (eAxis i)=c30rTod6TrueRindlerRecenterSlot r i • eAxis i:=by
 by_cases h:i=0
 · subst i
   simp [c30rTod6TrueRindlerAffineScale,c30rTod6TrueRindlerRecenterSlot,ContinuousLinearMap.smulRight_apply,axisRead,
     show (eAxis (0:Ix4)) 0=(1:ℝ) from rfl,←add_smul]
 · have eq:(eAxis i) 0=0:=by simp [eAxis,Ne.symm h]
   simp [c30rTod6TrueRindlerAffineScale,c30rTod6TrueRindlerRecenterSlot,h,ContinuousLinearMap.smulRight_apply,axisRead,eq]

/-- Changing the physical radius and the angular origin of a finite-rim blowup
does not change which original tensor is read. Its clock covector is unchanged;
the weights shown here are exactly those needed to use center angle estimates
on an entire punctured annulus in one common physical chart. -/
theorem c30rTod6_recentring_the_true_finite_angular_and_radial_observer_uses_the_same_original_tensor_and_only_the_explicit_conformal_and_spatial_ruler_factors
 {M:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 (X:E→M)(h:MetricField M)(μ ν κ ε r:ℝ)(a b:Ω)(z:E)(i j:Ix4):
 let T:=c30rTod6TrueRindlerAffineRecenter r b
 let c:=c30rTod6TrueRindlerRecenterSlot r
 c30rTod6OriginalPhysicalPositiveZoom X h μ ν κ (ε*r) (a+ε • b) z i j=
 r⁻¹^2*c i*c j*c30rTod6OriginalPhysicalPositiveZoom X h μ ν κ ε a (T z) i j:=by
 intro T c
 let f:=fun (e:ℝ)(q:Ω)(x:E)=>c30rTod5LiftArmScreen q+e • actualTwoRatioRindlerShape μ ν κ x
 let old:=f ε a
 let new:=f (ε*r) (a+ε • b)
 have same:new=old∘T:=funext (fun x=>c30rTod6_the_same_original_blowup_map_with_shifted_angular_origin_and_interior_radius_is_its_affine_recenter μ ν κ ε r a b x)
 have os:ContDiff ℝ ∞ old:=(contDiff_const (c:=c30rTod5LiftArmScreen a)).add ((contDiff_const (c:=ε)).smul (both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1)
 have der:fderiv ℝ new z=(fderiv ℝ old (T z)).comp (c30rTod6TrueRindlerAffineScale r):=by
   rw [same];exact (((os.differentiable (by simp)).differentiableAt).hasFDerivAt.comp z (tod6_true_recenter_derivative r b z)).fderiv
 let Jo:=normalizedRindlerShapeJacobian old (T z)
 let Jn:=normalizedRindlerShapeJacobian new z
 let H:=restMassActualNativeSpacetimeTensorPull X h (old (T z))
 let D:=Matrix.diagonal c
 have eq:Jn=Jo*D:=by
   ext k l
   rw [Matrix.mul_diagonal]
   change (fderiv ℝ new z (eAxis l)) k=(fderiv ℝ old (T z) (eAxis l)) k*c l
   rw [der,ContinuousLinearMap.comp_apply,tod6_true_recenter_column,map_smul]
   change c l*(fderiv ℝ old (T z) (eAxis l)) k=(fderiv ℝ old (T z) (eAxis l)) k*c l
   ring
 have gram:Jn.transpose*H*Jn=D*(Jo.transpose*H*Jo)*D:=by
   rw [eq,Matrix.transpose_mul]
   simp only [D,Matrix.diagonal_transpose,Matrix.mul_assoc]
 have event:new z=old (T z):=congrFun same z
 change (ε*r)⁻¹^2*(Jn.transpose*restMassActualNativeSpacetimeTensorPull X h (new z)*Jn) i j=
   r⁻¹^2*c i*c j*(ε⁻¹^2*(Jo.transpose*H*Jo) i j)
 rw [event]
 change (ε*r)⁻¹^2*(Jn.transpose*H*Jn) i j=_
 rw [gram,Matrix.mul_diagonal,Matrix.diagonal_mul]
 rw [_root_.mul_inv_rev ε r];ring

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_original_blowup_map_with_shifted_angular_origin_and_interior_radius_is_its_affine_recenter
#print axioms EMClassification.C30RSeatEnds.c30rTod6_recentring_the_true_finite_angular_and_radial_observer_uses_the_same_original_tensor_and_only_the_explicit_conformal_and_spatial_ruler_factors
