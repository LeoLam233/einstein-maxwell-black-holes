import C30RTod5EverySignedTerminalCoordinateReadsItsOriginalOrbitsLiteralLogarithmAndAngleOnBothPhysicalPages
import C30RTod5TheActualInnerAndOuterSwitchRadiiAreExactlyUnroundedOnBothPagesWithTheirTrueSignedRadialDerivativeR3

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {Q I E:Type*}[TopologicalSpace Q][Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y:I→Type*} [∀i,TopologicalSpace (Y i)] {J:I→Type*}

/-- The literal inverse of the original terminal chart and the
physical signed radius read the very same quotient point on both
pages. This is a statement on its whole actual open target, hence
also supplies the needed exact germ, not a first-order radius match. -/
theorem c30rTod5_each_inner_terminal_chart_reads_its_inverse_at_the_actual_log_of_its_whole_signed_physical_radius
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(c:I→ℝ)
    (p:I→OpenPartialHomeomorph ℝ ℝ)(θ:∀i,J i→OpenPartialHomeomorph (Y i) E)
    {φ:I→ℝ→ℝ}(D:C30RTod5SamePhysicalCutRadius e c φ)
    (L:(ℝ×E)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts
      (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σ i,J i) E)
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (read:∀j q,q∈(A.terminal j).source→
      ((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
    (j:Σi,J i)(g:ℝ)(gp:0<g)
    (shape:∀x,(p j.1) x=g*(Real.exp (-x)-Real.exp (-(c j.1)))) :
    let C:=A.closedWrittenDoubleCover.repackNative L
    let I₀:ActualFillingWrittenDoubleIndex Q (Σi,J i):=.inr j
    let ε:=c30rTod5OriginalRatioScale false (c j.1)
    let rad:=c30rTod5NativeSignedAffineRadius false ε g
    ∀z∈(C.chart I₀).target,
      let b:=L.symm z
      let q:=((C.chart I₀).symm z).val.2.val
      let s:=-Real.log (rad b.1)
      let y:=(θ j.1 j.2).symm b.2
      0<rad b.1 ∧ s∈(p j.1).source ∧ b.2∈(θ j.1 j.2).target ∧
      q∈(e j.1).source ∧ (e j.1) q=(s,y) ∧ (e j.1).symm (s,y)=q ∧
      |b.1|=(p j.1) s :=by
  intro C I₀ ε rad z Z b q s y
  have fit:L b∈(C.chart I₀).target:=by rw [L.apply_symm_apply];exact Z
  obtain ⟨Q,Dbb,Dθ,readq,readqs,_⟩:=
    c30rTod5_the_same_signed_terminal_inverse_reads_its_actual_old_orbit_using_exactly_its_own_log_and_angle_columns
      e c p θ D L A dom read j b fit
  let s₀:=(p j.1).symm |b.1|
  have h:(p j.1) s₀=|b.1|:=(p j.1).right_inv Dbb
  have rr:rad b.1=Real.exp (-s₀):=by
    change (4*Real.exp (-(c j.1)))/4+|b.1|/g=_
    rw [←h,shape,mul_div_cancel_left₀ _ gp.ne']
    ring
  have ss:s=s₀:=by
    change -Real.log (rad b.1)=_
    rw [rr,Real.log_exp,neg_neg]
  have e₀:((C.chart I₀).symm (L b)).val.2.val=q:=by
    dsimp only [b,q]
    rw [L.apply_symm_apply]
  refine ⟨rr.symm ▸ Real.exp_pos _,ss.symm ▸ (p j.1).map_target Dbb,Dθ,
    e₀ ▸ Q,?_,?_,?_⟩
  · rw [ss,←e₀];exact readq
  · rw [ss,←e₀];exact readqs
  · rw [ss,h]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_each_inner_terminal_chart_reads_its_inverse_at_the_actual_log_of_its_whole_signed_physical_radius
