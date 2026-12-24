import C30RTod5EveryTrueExtremeNativeComparisonPointKeepsItsOwnOriginalOrbitAndRescaledClockInTheReceivingFixedAlphaRoof
import C30RTod5OneActualExtremeAngularCoverChoosesOneComparisonRadiusBeforeAnyOfItsAdmissibleLateRootsAreSelectedR2
import C30RSeatHorizontalSourceClock

namespace EMClassification.Tod4
open Set Filter Function Topology Metric ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  [TopologicalSpace C][ChartedSpace Ω C][CompactSpace C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

private theorem tod5_original_Killing_norm_keeps_its_actual_value_at_every_time_of_the_same_native_orbit
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(p:Q)(t:ℝ):
    c30rOriginalF H (N.product (t,p)).val=c30rOriginalF H (N.product (0,p)).val:=by
  letI:=H.actualOrbitChartedSpace
  let e:=extChartAt CutModel p
  let z:=actualAxisRepack.symm ((0:ℝ),e p)
  let w:=actualAxisRepack.symm (t,e p)
  have pp:p∈e.source:=mem_extChartAt_source p
  have zI:c30rInsideSource H p z:=by
    change (actualAxisRepack (actualAxisRepack.symm ((0:ℝ),e p))).2∈e.target
    rw [actualAxisRepack.apply_symm_apply]
    exact e.map_source pp
  have wI:c30rInsideSource H p w:=by
    change (actualAxisRepack (actualAxisRepack.symm (t,e p))).2∈e.target
    rw [actualAxisRepack.apply_symm_apply]
    exact e.map_source pp
  have tr:w=z+t • eAxis 0:=c30rHeight_shift_of_zero (fun _=>t) (e p)
  have original(x:E)(hi:c30rInsideSource H p x):
      c30rGSharpFromOriginal N Qe p 1 x 0 0= -c30rOriginalF H (c30rSourceRoom N p x):=by
    rw [c30rEveryChartReadsSameSharpGlobalTensor N Qe p 1 x hi 0 0,c30rSharpIdentityAtOriginalParameter]
    change H.g (c30rSourceRoom N p x) (mfderiv STModel STModel (c30rSourceRoom N p) x (eAxis 0))
      (mfderiv STModel STModel (c30rSourceRoom N p) x (eAxis 0))=
      -(-H.g (c30rSourceRoom N p x) (H.T (c30rSourceRoom N p x)) (H.T (c30rSourceRoom N p x)))
    rw [c30rSourceClockIsOriginal N p x hi,neg_neg]
  have eq:c30rGSharpFromOriginal N Qe p 1 w=c30rGSharpFromOriginal N Qe p 1 z:=
    tr.symm ▸ (c30rTrueSourceScalarFlow N Qe p z zI t 1).2
  have G:=congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A 0 0) eq
  rw [original w wI,original z zI] at G
  have readE:(extChartAt CutModel p).symm (e p)=p:=e.left_inv pp
  have wz:c30rSourceRoom N p w=(N.product (t,p)).val:=by
    unfold c30rSourceRoom
    simp only [w,actualAxisRepack.apply_symm_apply,readE]
  have zz:c30rSourceRoom N p z=(N.product (0,p)).val:=by
    unfold c30rSourceRoom
    simp only [z,actualAxisRepack.apply_symm_apply,readE]
  rw [wz,zz] at G
  linarith only [G]

set_option maxHeartbeats 0 in
/-- Once the original local physical prices have been paid, the genuine
compact angular body chooses their one common comparison radius before
any late physical root can enter the quantifiers. Each point retains its
own actual receiving chart and native unscaled clock, even if the
parameters and native compact fillings differ between roots. -/
theorem c30rTod5_the_original_extreme_comparison_sphere_at_one_fixed_radius_has_all_its_native_lapses_and_receiving_angles_for_every_admitted_late_root
    {I:Type*}(N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:OpenPartialHomeomorph Q (ℝ×C))(P:StationaryFlow C)(Φ:C×ℝ→C)
    (Φ₀:∀y,Φ (y,0)=y)(Φa:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (σ:ℝ)(sig:σ^2=1)(ε:I→ℝ)(cut:I→ℕ)(u:I→Q→ℝ)(h:I→ℝ×C→ℝ)
    (lapse:I→Q→ℝ)(angle:I→C→V→ℝ)(room:I→C→V→Prop)
    (buf tol:ℝ)(bp:0<buf)(tp:0<tol):
    let sphere:=fun ρ:ℝ=>{q:Q|q∈e.source ∧ (e q).1= -Real.log ρ}
    let moved:=fun (v:I)(q:Q)=>Φ (P.eval (σ*u v q) (e q).2,ε v*(σ*u v q))
    let vH:=fun (v:I)(i:C)(x:V)=>ε v*h v (-Real.log (ε v*x 0),(chartAt Ω i).symm (x 1,x 2))
    let j:=fun (v:I)(i:C)=>actualGraphTiltedRepackImmersion (vH v i)
    let F:=c30rTod5CanonicalTravelSlots
    let time:=fun (v:I)(z:E)=>σ*((F z).1/ε v)
    let q:=fun (v:I)(i:C)(z:E)=>e.symm (-Real.log (ε v*(F z).2.1),
      P.eval (-((F z).1/ε v)) (Φ ((chartAt Ω i).symm (F z).2.2,-((F z).2.1*(F z).1))))
    (∀v:I,∀p∈sphere (ε v),
      let d:= -Real.log (ε v)
      ∀y:C,let f:=σ*u v (e.symm (d,y));h v (d,Φ (P.eval f y,Real.exp (-d)*f))=f)→
    (∀i:C,∃r>0,∃δ>0,∃M≥1,∀ρ∈Ioo (0:ℝ) δ,∃N:ℕ,∀v:I,N≤cut v→ε v=ρ→
      ∀x∈ball (c30rTod5ExtremeRatioOneSpatialFoot (chartAt Ω i i)) r,
        room v i x ∧ |lapse v (q v i (j v i x))|<tol ∧
        c30rOriginalF H (N₀.product (time v (j v i x),q v i (j v i x))).val≤1/2 ∧
        |angle v i x|≤M)→
    ∃δ>0,δ≤buf ∧ ∀ρ∈Ioo (0:ℝ) δ,∃(N:ℕ)(M:ℝ),1≤M ∧
      ∀v:I,N≤cut v→ε v=ρ→∀p∈sphere ρ,
      |lapse v p|<tol ∧ c30rOriginalF H (N₀.product (u v p,p)).val≤1/2 ∧
      c30rOriginalF H (N₀.product (0,p)).val≤1/2 ∧
      ∃i:C,moved v p∈(chartAt Ω i).source ∧
        let x:=c30rTod5ExtremeRatioOneSpatialFoot (chartAt Ω i (moved v p))
        let z:=j v i x
        room v i x ∧ |angle v i x|≤M ∧ q v i z=p ∧ time v z=u v p ∧
          fderiv ℝ (time v) z=(σ/ε v)•axisRead 0:=by
  intro sphere moved vH j F time q trace tile
  let Qprice(v:I)(p:Q)(i:C)(M:ℝ):Prop:=
    let x:=c30rTod5ExtremeRatioOneSpatialFoot (chartAt Ω i (moved v p))
    let z:=j v i x
    |lapse v p|<tol ∧ c30rOriginalF H (N₀.product (u v p,p)).val≤1/2 ∧
      moved v p∈(chartAt Ω i).source ∧ room v i x ∧ |angle v i x|≤M ∧
      q v i z=p ∧ time v z=u v p ∧ fderiv ℝ (time v) z=(σ/ε v)•axisRead 0
  have keep(v:I)(p:Q)(i:C)(m M:ℝ)(h:M≥m)(a:Qprice v p i m):Qprice v p i M:=by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩:=a
    exact ⟨h₁,h₂,h₃,h₄,h₅.trans h,h₆,h₇,h₈⟩
  have localPay(i:C):∃(U:Set C)(δ M:ℝ),IsOpen U ∧ i∈U ∧ 0<δ ∧ 1≤M ∧
      ∀ρ∈Ioo (0:ℝ) δ,∃N:ℕ,∀v:I,N≤cut v→ε v=ρ→∀p∈sphere ρ,moved v p∈U→Qprice v p i M:=by
    obtain ⟨r,rp,δ,δp,M,Mp,late⟩:=tile i
    let a:=chartAt Ω i
    obtain ⟨U,Uo,iU,Us,point⟩:=
      c30rTod5_one_true_fixed_alpha_spatial_comparison_ball_receives_an_open_neighborhood_in_the_same_original_angular_body
        a i (mem_chart_source Ω i) r rp
    refine ⟨U,δ,M,Uo,iU,δp,Mp,?_⟩
    intro ρ ρp
    obtain ⟨N,valid⟩:=late ρ ρp
    refine ⟨N,?_⟩
    intro v nv er p pp hi
    have pε:p∈sphere (ε v):=by rw [er];exact pp
    have ep:0<ε v:=by rw [er];exact ρp.1
    have iS:moved v p∈a.source:=Us hi
    let x:=c30rTod5ExtremeRatioOneSpatialFoot (a (moved v p))
    let z:=j v i x
    have got:q v i z=p ∧ time v z=u v p ∧ fderiv ℝ (time v) z=(σ/ε v)•axisRead 0:=
      c30rTod5_the_same_native_extreme_comparison_point_and_its_own_true_roof_are_identified_by_the_actual_moved_foot_and_unscaled_clock
        e P Φ Φ₀ Φa σ (ε v) sig ep (u v) (h v) p pε.1 pε.2 (trace v p pε) i iS
    obtain ⟨openRoom,Np,Fp,Ap⟩:=valid v nv er x (point (moved v p) hi)
    have here:|lapse v p|<tol:=by rw [←got.1];exact Np
    have samePhysical:(N₀.product (time v z,q v i z)).val=(N₀.product (u v p,p)).val:=by
      rw [got.1,got.2.1]
    have fHere:c30rOriginalF H (N₀.product (u v p,p)).val≤1/2:=by
      rw [←samePhysical];exact Fp
    exact ⟨here,fHere,iS,openRoom,Ap,got.1,got.2.1,got.2.2⟩
  obtain ⟨δ,δp,δb,measure⟩:=
    c30rTod5_one_finite_actual_extreme_cover_selects_a_single_physical_radius_and_one_receiving_window_for_each_true_sphere_event
       sphere ε cut moved Qprice buf bp keep localPay
  refine ⟨δ,δp,δb,?_⟩
  intro ρ ρp
  obtain ⟨N,M,Mp,atRadius⟩:=measure ρ ρp
  refine ⟨N,M,Mp,?_⟩
  intro v nv er p pp
  obtain ⟨i,hit⟩:=atRadius v nv er p pp
  have atZero:c30rOriginalF H (N₀.product (0,p)).val≤1/2:=by
    rw [←tod5_original_Killing_norm_keeps_its_actual_value_at_every_time_of_the_same_native_orbit N₀ Qe p (u v p)]
    exact hit.2.1
  exact ⟨hit.1,hit.2.1,atZero,i,hit.2.2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_extreme_comparison_sphere_at_one_fixed_radius_has_all_its_native_lapses_and_receiving_angles_for_every_admitted_late_root
