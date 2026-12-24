import C30RSeatSpin.OriginalPhysicalEachTruePositivePartOfTheFiniteCrossingTransfersItsOwnSingleOriginalChartHandR3

/-! The actual coordinate reflection in a finite crossing multiplies
the Jacobian sign by minus one. The copied old chart keeps its source
coordinate exactly; no arm or Maxwell form is replaced. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Matrix Tod4 SpinClifford
open scoped Matrix Topology ContDiff
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X]

theorem the_actual_two_copied_charts_have_exactly_the_old_transition_hand
    (A : ActualSpatialMetricAtlas X) (ρ : X≃ₜ X) (inv : ∀x,ρ (ρ x)=x)
    {p q x : X}
    (pCopy : A.chart (ρ p)=ρ.toOpenPartialHomeomorph.trans (A.chart p))
    (qCopy : A.chart (ρ q)=ρ.toOpenPartialHomeomorph.trans (A.chart q)) :
    actualFiniteCrossingJacobianSign A (ρ p) (ρ q) (ρ x)=
      actualFiniteCrossingJacobianSign A p q x := by
  have h : A.transition (ρ p) (ρ q)=A.transition p q := by
    funext y
    unfold ActualSpatialMetricAtlas.transition
    rw [pCopy,qCopy]
    change A.chart q (ρ (ρ.symm ((A.chart p).symm y)))=A.chart q ((A.chart p).symm y)
    rw [ρ.apply_symm_apply]
  have g : A.chart (ρ p) (ρ x)=A.chart p x := by
    rw [pCopy]
    change A.chart p (ρ (ρ x))=_
    rw [inv]
  unfold actualFiniteCrossingJacobianSign
  rw [h,g]

theorem the_actual_one_negative_regular_axis_switch_negates_the_copied_transition_hand
    (A : ActualSpatialMetricAtlas X) (ρ : X≃ₜ X) (inv : ∀x,ρ (ρ x)=x)
    {q k x : X}
    (copy : A.chart (ρ q)=ρ.toOpenPartialHomeomorph.trans (A.chart q))
    (xq : x∈(A.chart q).source) (xk : x∈(A.chart k).source)
    (rSmooth : ContDiffAt ℝ ∞ (A.chart k ∘ ρ ∘ (A.chart k).symm) (A.chart k x))
    (rDet : (actualSpatialJacobian (A.chart k ∘ ρ ∘ (A.chart k).symm) (A.chart k x)).det= -1) :
    actualFiniteCrossingJacobianSign A (ρ q) k (ρ x)=
      -actualFiniteCrossingJacobianSign A q k x := by
  let F := A.transition q k
  let R := A.chart k ∘ ρ ∘ (A.chart k).symm
  let y := A.chart q x
  have ys : A.chart (ρ q) (ρ x)=y := by
    rw [copy]
    change A.chart q (ρ (ρ x))=_
    rw [inv]
  have Fy : F y=A.chart k x := A.transition_reads xq
  have sym (z : X) : ρ.symm z=ρ z := by
    apply ρ.injective
    rw [ρ.apply_symm_apply,inv]
  let W := (A.chart q).target∩(A.chart q).symm ⁻¹' (A.chart k).source
  have wo : IsOpen W := (A.chart q).symm.continuousOn.isOpen_inter_preimage
    (A.chart q).open_target (A.chart k).open_source
  have yW : y∈W := by
    refine ⟨(A.chart q).map_source xq,?_⟩
    change (A.chart q).symm (A.chart q x)∈(A.chart k).source
    rwa [(A.chart q).left_inv xq]
  have g : A.transition (ρ q) k=ᶠ[𝓝 y]R∘F := by
    filter_upwards [wo.mem_nhds yW] with t ht
    unfold ActualSpatialMetricAtlas.transition
    rw [copy]
    change A.chart k (ρ.symm ((A.chart q).symm t))=
      A.chart k (ρ ((A.chart k).symm (A.chart k ((A.chart q).symm t))))
    have at_ : (A.chart q).symm t∈(A.chart k).source := ht.2
    rw [sym,(A.chart k).left_inv at_]
  have dF : DifferentiableAt ℝ F y := A.transitionDiff q k x ⟨xq,xk⟩
  have dR : DifferentiableAt ℝ R (F y) := by
    rw [Fy]
    exact rSmooth.differentiableAt (by simp)
  let d := (actualSpatialJacobian F y).det
  have D : (actualSpatialJacobian (A.transition (ρ q) k) y).det= -d := by
    unfold actualSpatialJacobian
    rw [g.fderiv_eq,(dR.hasFDerivAt.comp y dF.hasFDerivAt).fderiv,
      actual_spatial_transfer_comp,Matrix.det_mul,Fy]
    change (actualSpatialJacobian R (A.chart k x)).det*d= -d
    rw [rDet,neg_one_mul]
  have n : d≠0 :=
    (actual_finite_crossing_jacobian_sign_reads_the_same_absolute_determinant A q k x xq xk).1
  unfold actualFiniteCrossingJacobianSign
  rw [ys,D]
  change (if 0< -d then (1:ℝ) else -1)= -(if 0<d then (1:ℝ) else -1)
  rcases lt_or_gt_of_ne n with h | h
  · rw [if_pos (neg_pos.mpr h),if_neg (not_lt.mpr h.le),neg_neg]
  · rw [if_neg (not_lt.mpr (neg_nonpos.mpr h.le)),if_pos h]

#print axioms the_actual_two_copied_charts_have_exactly_the_old_transition_hand
#print axioms the_actual_one_negative_regular_axis_switch_negates_the_copied_transition_hand
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
