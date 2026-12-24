import C30RTod5TheExactOriginalInnerCapPairIsTheSameNativeFourMatrixWithItsTrueRadialAndTwoMovingAngularSlotsR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.ChartCovariance
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ang"=>ℝ×ℝ

private def c30rTod5PureSignedCapScaleMap (L:(ℝ×Ang)≃L[ℝ]SpaceModel)(l:ℝ):
    SpaceTimeModel→L[ℝ]SpaceTimeModel:=
  actualAxisRepack.symm.toContinuousLinearMap.comp
    ((axisRead 0).prod (L.toContinuousLinearMap.comp
      ((l • axisRead 1).prod ((axisRead 2).prod (axisRead 3)))))

private theorem c30rTod5_the_old_pure_signed_cap_read_literally_keeps_its_time_and_angular_tuple
    (L:(ℝ×Ang)≃L[ℝ]SpaceModel)(l:ℝ)(v:SpaceTimeModel):
    actualAxisRepack (c30rTod5PureSignedCapScaleMap L l v)=(v 0,L (l*v 1,(v 2,v 3))):=by
  change actualAxisRepack (actualAxisRepack.symm (v 0,L (l*v 1,(v 2,v 3))))=_
  exact actualAxisRepack.apply_symm_apply _

private theorem c30rTod5_the_old_pure_cap_radius_scale_is_a_true_spacetime_bijection
    (L:(ℝ×Ang)≃L[ℝ]SpaceModel)(l:ℝ)(ln:l≠0):
    Bijective (c30rTod5PureSignedCapScaleMap L l):=by
  let A:=c30rTod5PureSignedCapScaleMap L l
  constructor
  · intro u v E
    have ep:=congrArg actualAxisRepack E
    change actualAxisRepack (c30rTod5PureSignedCapScaleMap L l u)=
      actualAxisRepack (c30rTod5PureSignedCapScaleMap L l v) at ep
    rw [c30rTod5_the_old_pure_signed_cap_read_literally_keeps_its_time_and_angular_tuple,
      c30rTod5_the_old_pure_signed_cap_read_literally_keeps_its_time_and_angular_tuple] at ep
    have h₀:u 0=v 0:=congrArg Prod.fst ep
    have hh:(l*u 1,(u 2,u 3))=(l*v 1,(v 2,v 3)):=L.injective (congrArg Prod.snd ep)
    have h₁:u 1=v 1:=mul_left_cancel₀ ln (congrArg Prod.fst hh)
    have h₂:u 2=v 2:=congrArg (fun x:ℝ×Ang=>x.2.1) hh
    have h₃:u 3=v 3:=congrArg (fun x:ℝ×Ang=>x.2.2) hh
    ext i
    fin_cases i <;> assumption
  · intro y
    let q:=actualAxisRepack y
    let x:SpaceTimeModel:=WithLp.toLp 2 ![q.1,(L.symm q.2).1/l,(L.symm q.2).2.1,(L.symm q.2).2.2]
    refine ⟨x,actualAxisRepack.injective ?_⟩
    change actualAxisRepack (c30rTod5PureSignedCapScaleMap L l x)=q
    rw [c30rTod5_the_old_pure_signed_cap_read_literally_keeps_its_time_and_angular_tuple]
    change (q.1,L (l*((L.symm q.2).1/l),(L.symm q.2).2))=q
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ ln,Prod.mk.eta,L.apply_symm_apply]

/-- The signed cap's smooth four-dimensional rechart rescales the
physical gap coordinate alone, not the rounded coefficient in the
metric. It keeps the complete true angular screen and original time
column even on the artificial reflecting join. -/
def c30rTod5OldPureCapExactRadiusRechart (L:(ℝ×Ang)≃L[ℝ]SpaceModel)(l:ℝ)(ln:l≠0):
    SpaceTimeModel≃L[ℝ]SpaceTimeModel:=
  let A:=c30rTod5PureSignedCapScaleMap L l
  let B:=c30rTod5_the_old_pure_cap_radius_scale_is_a_true_spacetime_bijection L l ln
  ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr B.1) (LinearMap.range_eq_top.mpr B.2)

theorem c30rTod5_the_old_pure_cap_exact_radius_rechart_has_the_identical_four_physical_columns
    (L:(ℝ×Ang)≃L[ℝ]SpaceModel)(l:ℝ)(ln:l≠0)(w v:SpaceTimeModel):
    let F:=c30rTod5OldPureCapExactRadiusRechart L l ln
    actualAxisRepack (F w)=(w 0,L (l*w 1,(w 2,w 3))) ∧
    ∃ J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      J.toContinuousLinearMap=fderiv ℝ F w ∧
      c30rTod5TrueSignedTubeColumns L (fderiv ℝ F w v)=(v 0,l*v 1,(v 2,v 3)):=by
  intro F
  have read(x:SpaceTimeModel):actualAxisRepack (F x)=(x 0,L (l*x 1,(x 2,x 3))):=
    c30rTod5_the_old_pure_signed_cap_read_literally_keeps_its_time_and_angular_tuple L l x
  have D:fderiv ℝ F w=F.toContinuousLinearMap:=F.toContinuousLinearMap.hasFDerivAt.fderiv
  refine ⟨read w,F,D.symm,?_⟩
  rw [D]
  unfold c30rTod5TrueSignedTubeColumns
  change ((actualAxisRepack (F v)).1,L.symm (actualAxisRepack (F v)).2)=_
  rw [read]
  simp

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_old_pure_cap_exact_radius_rechart_has_the_identical_four_physical_columns
