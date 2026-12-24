import C30RTod6TheCenteredTimeAngleOfTheSameGraphInEveryActualFiniteEndZoomIsItsFullAnnularAngleOnTheOriginalUnchangedMaximalFilling
import C30RTod5TheActualTiltedGraphUsesItsExactReversePhysicalReaderToInheritTheOldMaximalEquationAndFutureNormalR3

namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix ContinuousLinearMap ClassificationInput Tod4 Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)

private theorem tod6_true_ruler_applied_to_any_actual_vector (r:ℝ)(v:E)(i:Ix4):
 c30rTod6TrueRindlerAffineScale r v i=c30rTod6TrueRindlerRecenterSlot r i*v i:=by
 by_cases h:i=0
 · subst i
   simp [c30rTod6TrueRindlerAffineScale,c30rTod6TrueRindlerRecenterSlot,axisRead,eAxis,ContinuousLinearMap.smulRight_apply] <;> ring
 · simp [c30rTod6TrueRindlerAffineScale,c30rTod6TrueRindlerRecenterSlot,axisRead,eAxis,ContinuousLinearMap.smulRight_apply,h,Ne.symm h]

/-- An isometry of the whole germ, not just a match of matrices at one point:
the two actual spacetime writers of this end are related by the displayed
affine map into the old metric in its true fixed positive units. Its tangent
map is onto and fixes the future written time vector. -/
theorem c30rTod6_the_actual_affine_center_change_is_a_genuine_ambient_isometry_for_the_original_finite_time_wedge_in_its_rescaled_units_at_every_event
 {M:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 (X:E→M)(h:MetricField M)(μ ν κ ε r:ℝ)(rp:0<r)(a b:Ω)(z:E):
 let T:=c30rTod6TrueRindlerAffineRecenter r b
 let G:=c30rTod6OriginalPhysicalPositiveZoom X h μ ν κ ε a
 let H:=c30rTod6OriginalPhysicalPositiveZoom X h μ ν κ (ε*r) (a+ε • b)
 let A:Cov2:=fun y=>r⁻¹^2 • G y
 WrittenIsometryAt H A T z ∧ Surjective (fderiv ℝ T z) ∧ fderiv ℝ T z (eAxis 0)=eAxis 0:=by
 intro T G H A
 let L:=c30rTod6TrueRindlerAffineScale r
 have td(y:E):HasFDerivAt T L y:=L.hasFDerivAt.const_add (c30rTod5LiftArmScreen b)
 have c(i:Ix4):c30rTod6TrueRindlerRecenterSlot r i≠0:=by by_cases e:i=0 <;> simp [c30rTod6TrueRindlerRecenterSlot,e,rp.ne']
 have li:Injective L:=by
   intro u v eq
   apply PiLp.ext;intro i
   have same:=congrArg (fun q:E=>q i) eq
   change c30rTod6TrueRindlerAffineScale r u i=c30rTod6TrueRindlerAffineScale r v i at same
   rw [tod6_true_ruler_applied_to_any_actual_vector,tod6_true_ruler_applied_to_any_actual_vector] at same
   exact mul_left_cancel₀ (c i) same
 have onto:Surjective L:=(LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp li
 have axis:L (eAxis 0)=eAxis 0:=by
   apply PiLp.ext;intro i
   rw [show L (eAxis 0) i=c30rTod6TrueRindlerRecenterSlot r i * eAxis 0 i from tod6_true_ruler_applied_to_any_actual_vector r _ i]
   by_cases e:i=0
   · subst i; simp [c30rTod6TrueRindlerRecenterSlot]
   · simp [c30rTod6TrueRindlerRecenterSlot,eAxis,e,Ne.symm e]
 refine ⟨⟨((contDiff_const (c:=c30rTod5LiftArmScreen b)).add L.contDiff).contDiffAt,Filter.Eventually.of_forall ?_⟩,(td z).fderiv.symm ▸ onto,(td z).fderiv.symm ▸ axis⟩
 intro y u v
 unfold immersionMetric
 rw [(td y).fderiv,chartB_eval,chartB_eval]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 change (r⁻¹^2*G (T y) i j)*((c30rTod6TrueRindlerAffineScale r u i)*(c30rTod6TrueRindlerAffineScale r v j))=H y i j*(u i*v j)
 rw [tod6_true_ruler_applied_to_any_actual_vector,tod6_true_ruler_applied_to_any_actual_vector,
    show H y i j = r⁻¹^2*c30rTod6TrueRindlerRecenterSlot r i*c30rTod6TrueRindlerRecenterSlot r j*G (T y) i j from
      c30rTod6_recentring_the_true_finite_angular_and_radial_observer_uses_the_same_original_tensor_and_only_the_explicit_conformal_and_spatial_ruler_factors X h μ ν κ ε r a b y i j]
 ring

/-- This is the actual immersion identity for every height and every spatial
point (including heights which have not yet been proved maximal). It supplies
both the germ and the spatial nonsingularity for geometric trace covariance. -/
theorem c30rTod6_the_two_physical_maximal_graph_writers_of_a_finite_recentering_are_literally_the_same_immersion_composed_with_its_nonsingular_spatial_reader
 (r:ℝ)(rp:0<r)(b:Ω)(u:V→ℝ):
 let T:=c30rTod6TrueRindlerAffineRecenter r b
 let S:=c30rTod6TrueRindlerSpatialRecenter r b
 T∘actualGraphTiltedRepackImmersion (u∘S)=actualGraphTiltedRepackImmersion u∘S ∧
 ContDiff ℝ ∞ S ∧ ∀x,(actualSpatialJacobian S x).det≠0:=by
 intro T S
 let D:=r • ContinuousLinearMap.id ℝ V
 have ds(x:V):HasFDerivAt S D x:=D.hasFDerivAt.const_add (b.1 • endUnitAxis 1+b.2 • endUnitAxis 2)
 have Di:Injective D:=by
   intro a c e
   have eq:r • a=r • c:=e
   have s:=congrArg (fun v:V=>r⁻¹ • v) eq
   simpa only [smul_smul,inv_mul_cancel₀ rp.ne',one_smul] using s
 let K:V≃ₗ[ℝ]V:=LinearEquiv.ofBijective D.toLinearMap ⟨Di,(LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mp Di⟩
 refine ⟨?_,(contDiff_const (c:=b.1 • endUnitAxis 1+b.2 • endUnitAxis 2)).add D.contDiff,?_⟩
 · funext x
   let t:=u (S x)
   obtain ⟨q0,q1,q2,q3⟩:=c30rTod6_the_true_affine_change_of_rindler_center_leaves_the_original_time_slot_fixed_and_affinely_rescales_only_its_three_spatial_slots r b (actualAxisRepack.symm (t,x))
   have s0:S x 0=r*x 0:=by simp [S,c30rTod6TrueRindlerSpatialRecenter,endUnitAxis]
   have s1:S x 1=b.1+r*x 1:=by simp [S,c30rTod6TrueRindlerSpatialRecenter,endUnitAxis]
   have s2:S x 2=b.2+r*x 2:=by simp [S,c30rTod6TrueRindlerSpatialRecenter,endUnitAxis]
   apply PiLp.ext;intro i;fin_cases i
   · exact q0
   · exact q1.trans s0.symm
   · exact q2.trans s1.symm
   · exact q3.trans s2.symm
 · intro x
   rw [actualSpatialJacobian,actual_spatial_transfer_det,(ds x).fderiv]
   exact K.isUnit_det'.ne_zero

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_affine_center_change_is_a_genuine_ambient_isometry_for_the_original_finite_time_wedge_in_its_rescaled_units_at_every_event
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_two_physical_maximal_graph_writers_of_a_finite_recentering_are_literally_the_same_immersion_composed_with_its_nonsingular_spatial_reader
