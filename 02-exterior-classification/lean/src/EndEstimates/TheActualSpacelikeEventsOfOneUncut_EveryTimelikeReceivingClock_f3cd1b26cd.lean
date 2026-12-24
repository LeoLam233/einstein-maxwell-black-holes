import C30RTod6TheUncutSpatialChartsOfTheRealCompactADMExhaustionGenerateOneGeometricRecedingFamilyWithItsOwnSmoothObserverAfterPhysicalTimeMixing
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

private theorem positivePhysicalSheetIsTransverseAtEveryTrueEvent6 (B:Cov2)(z:E)(D:V→L[ℝ]E)
 (sp:∀v:V,v≠0→0<chartB B z (D v) (D v))(time:chartB B z (eAxis 0) (eAxis 0)<0):
 let π: E→L[ℝ]V:=(ContinuousLinearMap.snd ℝ ℝ V).comp actualAxisRepack.toContinuousLinearMap
 Injective (π.comp D):=by
 intro π
 intro a b ab
 by_contra diff
 let v:=a-b
 have vn:v≠0:=sub_ne_zero.mpr diff
 have no:π (D v)=0:=by
   change π (D (a-b))=0
   rw [map_sub,map_sub,sub_eq_zero]
   exact ab
 let k:ℝ:=(actualAxisRepack (D v)).1
 have axis:actualAxisRepack.symm ((1:ℝ),(0:V))=eAxis 0:=by
   apply actualAxisRepack.injective
   rw [actualAxisRepack.apply_symm_apply,actual_axisRepack_axis0]
 have line:D v=k • eAxis 0:=by
   rw [←axis,←map_smul]
   apply actualAxisRepack.injective
   rw [actualAxisRepack.apply_symm_apply]
   have nn:(actualAxisRepack (D v)).2=0:=by simpa [π] using no
   exact Prod.ext (by simp [k]) (by simpa only [Prod.smul_snd,smul_zero] using nn)
 have pos:=sp v vn
 rw [line] at pos
 simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul] at pos
 have le:k*(k*chartB B z (eAxis 0) (eAxis 0))≤0:=by
   rw [←mul_assoc];exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg k) time.le
 exact (not_lt_of_ge le) pos

/-- An actual positive induced spacelike immersion is a graph in a real
timelike clock. Both inverse and height are produced on an open spatial
patch from the given events; no independent choice of reparameterization
or second graph is required. -/
theorem c30rTod6_a_genuine_spacelike_physical_immersion_has_its_own_smooth_spatial_reparameterization_and_its_true_single_height_in_every_timelike_receiving_clock
 (B:Cov2)(Z:V→E)(O:Opens V)(a:V)(oa:a∈O)(sm:ContDiffOn ℝ ∞ Z O)
 (sp:∀q∈O,∀v:V,v≠0→0<chartB B (Z q) (fderiv ℝ Z q v) (fderiv ℝ Z q v))
 (time:∀q∈O,chartB B (Z q) (eAxis 0) (eAxis 0)<0):
 ∃(e:OpenPartialHomeomorph V V)(w:V→ℝ),a∈e.source ∧ e.source⊆O ∧
 (∀q,e q=(actualAxisRepack (Z q)).2) ∧ (∀x,w x=(actualAxisRepack (Z (e.symm x))).1) ∧
 ContDiffOn ℝ ∞ e.symm e.target ∧ ContDiffOn ℝ ∞ w e.target ∧
 ∀x∈e.target,actualGraphTiltedRepackImmersion w x=Z (e.symm x):=by
 let π:E→L[ℝ]V:=(ContinuousLinearMap.snd ℝ ℝ V).comp actualAxisRepack.toContinuousLinearMap
 let τ:E→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ V).comp actualAxisRepack.toContinuousLinearMap
 let f:V→V:=π∘Z
 have zs(q:V)(hq:q∈O):ContDiffAt ℝ ∞ Z q:=sm.contDiffAt (O.isOpen.mem_nhds hq)
 have fs(q:V)(hq:q∈O):ContDiffAt ℝ ∞ f q:=π.contDiff.contDiffAt.comp q (zs q hq)
 have deriv(q:V)(hq:q∈O):fderiv ℝ f q=π.comp (fderiv ℝ Z q):=
    (π.hasFDerivAt.comp q ((zs q hq).differentiableAt (by simp)).hasFDerivAt).fderiv
 have inj(q:V)(hq:q∈O):Injective (fderiv ℝ f q):=by
   rw [deriv q hq]
   exact positivePhysicalSheetIsTransverseAtEveryTrueEvent6 B (Z q) (fderiv ℝ Z q) (sp q hq) (time q hq)
 let J(q:V)(hq:q∈O):V≃L[ℝ]V:=(LinearEquiv.ofBijective (fderiv ℝ f q).toLinearMap
   ⟨inj q hq,LinearMap.injective_iff_surjective.mp (inj q hq)⟩).toContinuousLinearEquiv
 have jac(q:V)(hq:q∈O):HasFDerivAt f (J q hq).toContinuousLinearMap q:=((fs q hq).differentiableAt (by simp)).hasFDerivAt
 let p:OpenPartialHomeomorph V V:=(fs a oa).toOpenPartialHomeomorph f (jac a oa) (by simp)
 let e:=p.restrOpen (O:Set V) O.isOpen
 let w:V→ℝ:=fun x=>τ (Z (e.symm x))
 have ef:(e:V→V)=f:=rfl
 have pa:a∈p.source:=(fs a oa).mem_toOpenPartialHomeomorph_source (jac a oa) (by simp)
 have inside:e.source⊆(O:Set V):=fun _ eq=>eq.2
 have rev(x:V)(hx:x∈e.target):ContDiffAt ℝ ∞ e.symm x:=
   e.contDiffAt_symm hx (by rw [ef];exact jac _ (inside (e.map_target hx))) (by rw [ef];exact fs _ (inside (e.map_target hx)))
 refine ⟨e,w,⟨pa,oa⟩,inside,fun _=>rfl,fun _=>rfl,fun x hx=>(rev x hx).contDiffWithinAt,?_,?_⟩
 · intro x hx
   exact (τ.contDiff.contDiffAt.comp x ((zs _ (inside (e.map_target hx))).comp x (rev x hx))).contDiffWithinAt
 · intro x hx
   apply actualAxisRepack.injective
   change actualAxisRepack (actualAxisRepack.symm (w x,x))=actualAxisRepack (Z (e.symm x))
   rw [actualAxisRepack.apply_symm_apply]
   exact Prod.ext rfl (e.right_inv hx).symm

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_a_genuine_spacelike_physical_immersion_has_its_own_smooth_spatial_reparameterization_and_its_true_single_height_in_every_timelike_receiving_clock
