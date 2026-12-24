import C30RTod6TheActualSpacelikeEventsOfOneUncutPhysicalFillingProduceTheirOwnSmoothOpenSpatialInverseAndOneTrueHeightInEveryTimelikeReceivingClock
import C30RTod6TheUnchangedPhysicalFiniteZoomAlreadyGivesAllFourOriginalLorentzLegsAndNegativeDeterminantOnTheWholeRealErnstParameterChamberFromItsOneUndeformedImmersion
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology TopologicalSpace Tod3.ChartCovariance
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

/-- On a real chamber an actual physical change reading a nondegenerate
four-metric already supplies its own two-way chart. Neither a second
isometry nor a separately verified inverse Jacobian is requested. -/
theorem c30rTod6_the_true_metric_germ_of_a_same_event_four_dimensional_end_reread_produces_its_own_smooth_inverse_and_both_written_isometries
 (B G:Cov2)(U:Opens E)(χ:E→E)(z:E)(zu:z∈U)
 (smooth:∀x∈U,ContDiffAt ℝ ∞ χ x)(reg:∀x∈U,IsUnit (B x).det)
 (pair:∀x∈U,∀u v:E,chartB G (χ x) (fderiv ℝ χ x u) (fderiv ℝ χ x v)=chartB B x u v):
 ∃e:OpenPartialHomeomorph E E,z∈e.source ∧ e.source⊆(U:Set E) ∧ (e:E→E)=χ ∧
   (∀x∈e.source,WrittenIsometryAt B G χ x) ∧
   (∀y∈e.target,ContDiffAt ℝ ∞ e.symm y ∧ WrittenIsometryAt G B e.symm y):=by
 have inj(x:E)(hx:x∈U):Injective (fderiv ℝ χ x):=by
   intro a b h
   apply horizon_chartB_injective_of_det B x (reg x hx)
   ext w
   rw [←pair x hx a w,←pair x hx b w,h]
 let J(x:E)(hx:x∈U):E≃L[ℝ]E:=(LinearEquiv.ofBijective (fderiv ℝ χ x).toLinearMap
   ⟨inj x hx,LinearMap.injective_iff_surjective.mp (inj x hx)⟩).toContinuousLinearEquiv
 have jac(x:E)(hx:x∈U):HasFDerivAt χ (J x hx).toContinuousLinearMap x:=
   ((smooth x hx).differentiableAt (by simp)).hasFDerivAt
 let p:OpenPartialHomeomorph E E:=(smooth z zu).toOpenPartialHomeomorph χ (jac z zu) (by simp)
 let e:=p.restrOpen (U:Set E) U.isOpen
 have ec:(e:E→E)=χ:=rfl
 have center:z∈e.source:=⟨(smooth z zu).mem_toOpenPartialHomeomorph_source (jac z zu) (by simp),zu⟩
 have inside:e.source⊆(U:Set E):=fun _ a=>a.2
 have inverse(y:E)(ey:y∈e.target):ContDiffAt ℝ ∞ e.symm y:=
   e.contDiffAt_symm ey (by rw [ec];exact jac _ (inside (e.map_target ey)))
      (by rw [ec];exact smooth _ (inside (e.map_target ey)))
 have undo(y:E)(ey:y∈e.target)(w:E):
     fderiv ℝ χ (e.symm y) (fderiv ℝ e.symm y w)=w:=by
   have h:(χ∘e.symm)=ᶠ[𝓝 y]id:=by
     filter_upwards [e.open_target.mem_nhds ey] with a ha
     change χ (e.symm a)=a
     rw [←ec];exact e.right_inv ha
   have ch:=fderiv_comp y ((smooth _ (inside (e.map_target ey))).differentiableAt (by simp))
     ((inverse y ey).differentiableAt (by simp))
   have eq:=congrArg (fun L:E→L[ℝ]E=>L w) (ch.symm.trans h.fderiv_eq)
   simpa only [ContinuousLinearMap.comp_apply,fderiv_id,ContinuousLinearMap.id_apply] using eq
 refine ⟨e,center,inside,ec,?_,?_⟩
 · intro x hx
   refine ⟨(smooth x (inside hx)).of_le (by simp),?_⟩
   filter_upwards [U.isOpen.mem_nhds (inside hx)] with a ha
   exact pair a ha
 · intro y hy
   refine ⟨inverse y hy,(inverse y hy).of_le (by simp),?_⟩
   filter_upwards [e.open_target.mem_nhds hy] with a ha
   intro u v
   change chartB B (e.symm a) (fderiv ℝ e.symm a u) (fderiv ℝ e.symm a v)=chartB G a u v
   rw [←pair _ (inside (e.map_target ha)),undo a ha u,undo a ha v,←ec,e.right_inv ha]

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_true_metric_germ_of_a_same_event_four_dimensional_end_reread_produces_its_own_smooth_inverse_and_both_written_isometries
