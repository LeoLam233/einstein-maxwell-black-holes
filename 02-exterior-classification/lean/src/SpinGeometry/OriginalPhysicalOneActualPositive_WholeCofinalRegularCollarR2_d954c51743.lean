import C30RSeatSpin.OriginalPhysicalTheSameAlreadySelectedFiniteRoofIsTheUniqueBoundedMaterialRootOnItsWholeActualAngularFootR3
import C30RSeatSpin.OriginalPhysicalTheSameLocallyUniqueMaterialRoofsPatchAndReadEveryOriginalStationaryAngleR2
import C30RSeatSpin.OriginalPhysicalTheSameOriginalClosedLogRosterSuppliesItsOwnTopologicalCollarBeforeTheTrueFiniteRecutR2
import C30RSeatSpin.OriginalPhysicalTheSameTrueBoundedFiniteRoofProducesItsOwnCofinalRegularReflectingCollarR3
import C30RTod6TheSameFinalSignedPositiveRoomContainsOneTrueWholeProductWhoseUnscaledHyperbolicRadiusHasStrictDerivative

/-! On one counted original nondegenerate end, patch the already chosen
physical roofs of the actual uncut section, retaining its angular time
hand and the genuine original co-rotating action. The regular collar and
its original closed-cut topology are produced, not assumed. -/
namespace EMClassification.Tod4
open Set Filter Function Metric Topology TopologicalSpace
open Tod3.RestHarmonic Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open EMClassification.C30RSeatEnds
open Tod3.SpinObstruction Tod3.SpinObstruction.C30RSeatSpin Tod3.SpinEnd
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
variable {M S Y:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
 [TopologicalSpace Y][CompactSpace Y][Nonempty Y]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

def C30RTod2ActualFinalPositiveFiniteCollarOnItsOwnOriginalLogBook
    (e:OpenPartialHomeomorph Q (ℝ×Y))(act:StationaryFlow Y)(w:Q→ℝ)(κ sign B:ℝ):Prop:=
  let u:=fun q:Q=>sign*w q
  ∃d>0,∃h:ℝ×Y→ℝ,
    let A:=Ioo (0:ℝ) d×ˢ(univ:Set Y)
    let x:=fun p:ℝ×Y=>p.1*Real.cosh (κ*h p)
    ContinuousOn h A ∧
    (∀p∈A,h p∈Icc (-B) B ∧ ∀t∈Icc (-B) B,
      t=u (e.symm (-Real.log p.1,act.eval (-t) p.2))↔t=h p) ∧
    ∃ (b c:ℝ) (k:OpenPartialHomeomorph Q (ℝ×Y))(v:ℝ×Y→ℝ)
      (T W:ActualTopologicalProductCollar Q Y),
    let U:=Ioo (0:ℝ) c×ˢ(univ:Set Y)
    let X:=fun q:Q=>Real.exp (-(e q).1)*Real.cosh (κ*u q)
    0<c ∧ Real.exp (-b)≤d ∧ k.target=U ∧
    (∀q,q∈k.source↔q∈e.source∧b<(e q).1∧0<X q∧X q<c) ∧
    (∀q∈k.source,k q=(X q,act.eval (u q) (e q).2)) ∧
    (∀p∈U,(v p,p.2)∈A ∧ x (v p,p.2)=p.1 ∧
      k.symm p=e.symm (-Real.log (v p),act.eval (-h (v p,p.2)) p.2)) ∧
    (∀q:Q,q∈T.U↔q∈e.source∧T.lower<(e q).1) ∧
    ((W.U:Set Q)⊆k.source) ∧ ((W.U:Set Q)⊆T.U) ∧
    (∀q:W.U,(W.coordinates q).1=(k q.val).2 ∧ Real.exp (-(W.coordinates q).2.val)=(k q.val).1) ∧
    ∀t:ℝ,W.lower<t→∃s:ℝ,T.lower<s∧
      (actualSpinTrueOpenTailAbovePhysicalHeight T s:Set Q)⊆actualSpinTrueOpenTailAbovePhysicalHeight W t

theorem c30rTod2_one_actual_positive_finite_end_of_the_original_uncut_solution_builds_its_own_whole_bounded_material_roof_and_true_cofinal_reflecting_collar
    {I:Type*}(C:ActualGraphNativeLogClockCollars Q I)(i:I)
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:OpenPartialHomeomorph Q (ℝ×Y))(act:StationaryFlow Y)
    (ac:Continuous (fun p:ℝ×Y=>act.eval p.1 p.2))
    (eRoom:(C.room i:Set Q)=e.source)(eDepth:C.depth i=fun q=>(e q).1)
    (w:Q→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1)(κ sign lo b₀ B:ℝ)
    (bp:0≤B)(sigma:sign^2=1)(targets:∀a>lo,∀u:Y,(a,u)∈e.target)
    (height:∀q∈e.source,b₀≤(e q).1→|w q|≤B)
    (physical:∀y:Y,∃(k:OpenPartialHomeomorph Y Ω)(X:E→M)(g:ℝ→Cov2)(g₁:Cov2)(W:Opens E)(μ ν:ℝ),
      y∈k.source ∧ C30RTod6SamePhysicalPositiveSectorForAnOriginalUncutEnd Qe N e k act X g g₁ W κ μ ν sign lo (k y) ∧
        C30RTod6TheTrueUnscaledSignedLimitHasAnEntireRegularInvertibleMeridianProduct Qe N e k act X g κ μ ν sign (k y) w B)
    :
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    ContMDiff CutModel RModel ∞ w →
    (∀p,c30rZeroPhysicalGraphLaw N Qe p (c30rNativeHeight H w p)) →
    C30RTod2ActualFinalPositiveFiniteCollarOnItsOwnOriginalLogBook e act w κ sign B:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro ws law
  let u:=fun q:Q=>sign*w q
  let F:=fun p:ℝ×Y=>fun t:ℝ=>u (e.symm (-Real.log p.1,act.eval (-t) p.2))
  have opens(y:Y):∃ O:Set Y,IsOpen O ∧ y∈O ∧
    ∃d>0,∃v:ℝ×Y→ℝ,
      let U:=Ioo (0:ℝ) d×ˢO
      ContinuousOn v U ∧ ∀p∈U,v p∈Icc (-B) B ∧
        (∀t∈Icc (-B) B,t=F p t↔t=v p) ∧
        (∃D>0,HasDerivAt (fun r:ℝ=>r*Real.cosh (κ*v (r,p.2))) D p.1):=by
    obtain ⟨k,X,g,g₁,W,μ,ν,yes,inRoom,graph⟩:=physical y
    obtain ⟨raw,W',A,small,r,b,rad,v,ρ,l,half,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,owns,full⟩:=graph
    obtain ⟨O₀,d₀,y₀,Osmall,d₀p,d₀r,whole⟩:=full
    have obs(p:ℝ×Ω)(pO:p∈Ioo (0:ℝ) d₀×ˢ(O₀:Set Ω)):
        |v p|≤B ∧ sign*v p=w (e.symm (-Real.log p.1,act.eval (-v p) (k.symm p.2))) ∧
        0<deriv (fun r:ℝ=>r*Real.cosh (κ*v (r,p.2))) p.1:=by
      have inSmall:p∈Ioo (0:ℝ) r×ˢ(small:Set Ω):=⟨⟨pO.1.1,pO.1.2.trans_le d₀r⟩,Osmall pO.2⟩
      exact ⟨(whole p pO).1,(owns p inSmall).2.2.2.1,(whole p pO).2.2.2⟩
    obtain ⟨O,Oo,oy,_target,d,dp,_dl,_dr,vc,pay⟩:=
      c30rTod2_the_actual_already_selected_signed_positive_roof_is_the_unique_bounded_material_intersection_on_an_entire_true_open_angular_foot
        N Qe e k act ac X g g₁ W κ μ ν sign lo B y yes bp sigma targets inRoom w gap O₀ y₀ d₀ d₀p v obs ws law
    exact ⟨O,Oo,oy,d,dp,fun p=>v (p.1,k p.2),vc,pay⟩
  obtain ⟨d,dp,h,hc,full⟩:=
    c30rTod2_the_actual_locally_unique_corotating_material_roofs_patch_on_one_whole_positive_radial_product F κ B opens
  let b:=max (max lo b₀) (-Real.log d)+1
  have bl:lo<b:=((le_max_left lo b₀).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have bh:b₀<b:=((le_max_right lo b₀).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have small:Real.exp (-b)≤d:=by
    have le:-Real.log d≤b:=(le_max_right _ _).trans (le_add_of_nonneg_right (by norm_num))
    rw [←Real.exp_log dp]; exact Real.exp_le_exp.mpr (by linarith only [le])
  have absSign:|sign|=1:=by rw [←Real.sqrt_sq_eq_abs,sigma,Real.sqrt_one]
  have range(q:Q)(qE:q∈e.source)(bq:b<(e q).1):u q∈Icc (-B) B:=by
    apply abs_le.mp
    change |sign*w q|≤B
    rw [abs_mul,absSign,one_mul]
    exact height q qE (bh.trans bq).le
  let bOld:=max lo (C.start i)+1
  have sl:lo<bOld:=(le_max_left _ _).trans_lt (lt_add_one _)
  obtain ⟨T,Tw,Tdom,Tread⟩:=
    c30rTod2_the_same_original_closed_log_roster_itself_pays_the_topological_collar_before_its_final_regular_recut
      C i e bOld ((le_max_right _ _).trans (le_add_of_nonneg_right (by norm_num)))
      eRoom eDepth (fun a A=>targets a (sl.trans A))
  have Tsrc:∀q:Q,q∈T.U↔q∈e.source∧T.lower<(e q).1:=by simpa only [Tw] using Tdom
  have hcF:Continuous u:=continuous_const.mul ws.continuous
  obtain ⟨c,cp,k,v,tar,src,read,inv,W,Wk,WT,Wr,cofinal⟩:=
    c30rTod2_the_same_bounded_uncut_material_roof_gives_the_actual_cofinal_reflecting_collar_with_its_genuine_original_radial_and_angular_reader
      T e lo b B d κ bl dp small targets Tsrc (fun q=>(Tread q).2) act.eval ac act.zero act.add u hcF range h hc full
  exact ⟨d,dp,h,hc,(fun p hp=>⟨(full p hp).1,(full p hp).2.1⟩),
    b,c,k,v,T,W,cp,small,tar,src,read,inv,Tsrc,Wk,WT,Wr,cofinal⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_one_actual_positive_finite_end_of_the_original_uncut_solution_builds_its_own_whole_bounded_material_roof_and_true_cofinal_reflecting_collar
