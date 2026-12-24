import TOD6_OTHER_END_ACTUAL_C30R_TWO_ACTUAL_REGISTERED_MOVING_CORNER_MARKS_OWN_THE_NORMALIZED_POSITIVE_HALF_PAIR_AND_RECIPROCAL_TRUE_STATIONARY_TRANSPORT_FOR_ANY_POSITIVE_OUTGOING_GAUGES_R3
import C30RSeatEndsEveryCompactMaterialOriginSetHasOneFutureObserverAndCanonicalPositiveAxes
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [MeasurableSpace M][BorelSpace M]

/-- Reciprocal rebalancing of the two actual exponential legs preserves
the precise half-normalization and both physical time orientations. -/
theorem both_reciprocally_balanced_original_normal_legs_at_the_same_genuine_double_mark_have_their_true_null_squares_physical_future_and_past_signs_and_exact_half_pairing
 {H:ClassificationInput (M:=M) (S:=S)} {l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)}
 (A:H.ActualDoubleAxisMark l)(f w:ℝ)(fp:0<f):
 let k:=Real.exp (-w) • A.gaugedOutgoing f;let n:=Real.exp w • A.gaugedIncoming f
 H.g l.point k k=0 ∧ H.g l.point n n=0 ∧ H.g l.point k n=1/2 ∧
 FutureCausal H.g H.timeDirection l.point k ∧ FutureCausal H.g H.timeDirection l.point (-n):=by
 intro k n
 let p:=l.point;let G:ChartBilinear:=H.g p
 let K:SpaceTimeModel:=(A.phase true).2;let N:SpaceTimeModel:=(A.phase false).2
 have data:=A.room.the_two_selected_native_outgoing_corner_axes_are_physically_future_and_past_null_for_the_actual_original_time_direction_and_have_strictly_positive_cross_pairing A.orientation
 have rawK:G K K=0 ∧ FutureCausal H.g H.timeDirection p K:=by
   change H.g l.point (A.foot true).trueOutgoingClockColumn (A.foot true).trueOutgoingClockColumn=0 ∧ FutureCausal H.g H.timeDirection l.point (A.foot true).trueOutgoingClockColumn
   rw [A.column true]
   simpa only [ite_true] using And.intro data.1 data.2.2.1
 have rawN:G N N=0 ∧ FutureCausal H.g H.timeDirection p (-N):=by
   change H.g l.point (A.foot false).trueOutgoingClockColumn (A.foot false).trueOutgoingClockColumn=0 ∧ FutureCausal H.g H.timeDirection l.point (-(A.foot false).trueOutgoingClockColumn)
   rw [A.column false]
   simpa only [Bool.false_eq_true,ite_false,neg_neg] using And.intro data.2.1 data.2.2.2.1
 obtain ⟨pre,half⟩:=A.each_arbitrarily_gauged_true_outgoing_axis_has_its_own_positive_pair_and_half_normalized_reciprocal_incoming_axis f fp
 let c:=Real.exp (-w)*f
 let d:=Real.exp w*(2*G (A.gaugedOutgoing f) N)⁻¹
 have cp:0<c:=mul_pos (Real.exp_pos _) fp
 have dp:0<d:=mul_pos (Real.exp_pos _) (inv_pos.mpr (mul_pos (by norm_num) pre))
 have ks:k=c • K:=by change Real.exp (-w) • (f • K)=_;rw [smul_smul]
 have ns:n=d • N:=by change Real.exp w • ((2*G (A.gaugedOutgoing f) N)⁻¹ • N)=_;rw [smul_smul]
 have scl (a b:ℝ)(v u:SpaceTimeModel):G (a • v) (b • u)=a*b*G v u:=by
   simp only [map_smul,smul_apply,smul_eq_mul];ring
 have fut (r:ℝ)(rp:0<r)(v:SpaceTimeModel)(vf:FutureCausal H.g H.timeDirection p v):FutureCausal H.g H.timeDirection p (r • v):=by
   constructor
   · change G (r • v) (r • v)≤0
     rw [scl];exact mul_nonpos_of_nonneg_of_nonpos (mul_pos rp rp).le vf.1
   · change G (r • v) (H.timeDirection p)<0
     simp only [map_smul,smul_apply,smul_eq_mul];exact mul_neg_of_pos_of_neg rp vf.2
 change G k k=0 ∧ G n n=0 ∧ G k n=1/2 ∧ _ 
 refine ⟨?_,?_,?_,ks ▸ fut c cp K rawK.2,?_⟩
 · rw [ks,scl,rawK.1,mul_zero]
 · rw [ns,scl,rawN.1,mul_zero]
 · change G (Real.exp (-w) • A.gaugedOutgoing f) (Real.exp w • A.gaugedIncoming f)=1/2
   rw [scl,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
   exact half
 · rw [ns,←smul_neg];exact fut d dp (-N) rawN.2

/-- The return fixes the *same* angular map, not just its image.
Differentiation fixes each native tangent vector.  The two genuine
non-unit normal weights then annihilate the mixed original metric rows. -/
theorem on_the_real_angular_surface_fixed_by_this_stationary_time_the_two_nonunit_normal_eigenlegs_are_orthogonal_to_the_actual_derivative_of_its_same_physical_point_map
 {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C]
 (H:ClassificationInput (M:=M) (S:=S))(q:C→M)(m:C)(T a:ℝ)(k n:SpaceTimeModel)
 (qs:MDifferentiableAt 𝓘(ℝ,ℝ×ℝ) STModel q m)(fixed:∀z,H.flow.eval T (q z)=q z)(gt:1<a)
 (plus:H.framePush T (q m) k=a • k)(minus:H.framePush T (q m) n=a⁻¹ • n):
 ∀v:ℝ×ℝ,let U:SpaceTimeModel:=mfderiv 𝓘(ℝ,ℝ×ℝ) STModel q m v
 H.framePush T (q m) U=U ∧ H.g (q m) k U=0 ∧ H.g (q m) n U=0:=by
 intro v U
 let I:=𝓘(ℝ,ℝ×ℝ)
 let p:=q m
 let G:ChartBilinear:=H.g p
 let L:SpaceTimeModel→L[ℝ]SpaceTimeModel:=H.framePush T p
 have df:MDifferentiableAt STModel STModel (H.flow.eval T) p:=(H.metric_stationary T).1.contMDiffAt.mdifferentiableAt (by simp)
 have same:H.flow.eval T∘q=q:=funext fixed
 have ud:L U=U:=by
   have rc:=mfderiv_comp_apply m df qs v
   change (show SpaceTimeModel from mfderiv I STModel (H.flow.eval T∘q) m v)=L U at rc
   exact rc.symm.trans (congrArg (fun (f:C→M)=>(show SpaceTimeModel from mfderiv I STModel f m v)) same)
 let mt:M→ChartBilinear:=fun z=>H.g z
 have mtp:mt (H.flow.eval T p)=G:=congrArg mt (fixed m)
 have row(c:ℝ)(x:SpaceTimeModel)(eq:L x=c • x)(other:c≠1):G x U=0:=by
   have val:=H.framePush_pair T p x U
   change mt (H.flow.eval T p) (L x) (L U)=G x U at val
   rw [mtp,ud,eq] at val
   change G (c • x) U=G x U at val
   simp only [map_smul,smul_apply,smul_eq_mul] at val
   have zero:(c-1)*G x U=0:=by linarith only [val]
   exact (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr other)
 have ai:a⁻¹≠1:=by
   intro h
   have eq:a=1:=by simpa only [inv_inv,inv_one] using congrArg (fun z:ℝ=>z⁻¹) h
   exact (ne_of_gt gt) eq
 exact ⟨ud,row a k plus (ne_of_gt gt),row a⁻¹ n minus ai⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.both_reciprocally_balanced_original_normal_legs_at_the_same_genuine_double_mark_have_their_true_null_squares_physical_future_and_past_signs_and_exact_half_pairing
#print axioms EMClassification.C30RSeatEnds.on_the_real_angular_surface_fixed_by_this_stationary_time_the_two_nonunit_normal_eigenlegs_are_orthogonal_to_the_actual_derivative_of_its_same_physical_point_map
