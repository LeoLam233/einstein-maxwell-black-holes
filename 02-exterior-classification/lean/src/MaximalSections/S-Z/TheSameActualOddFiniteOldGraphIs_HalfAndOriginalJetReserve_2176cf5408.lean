import C30RTod5TheSameMeasuredSignedWeakJetCreatesItsOwnNativeCompactEllipticChamberBeforeTestingAnyEquationR4
import C30RTod5TheActualOddFiniteHalfAndItsOwnCompactJetChamberGiveAllNeededFullFluxAndSourceBoundsWithoutASeparateBoundaryDatum
import C30RTod5TheSameGenuineOddFiniteHeightInheritsItsEntireOriginalSignedWeakMaximalEquationAndTheNeededLocalIntegrableJetsR3
import C30RTod5TheSameGenuineLocallyReflectedOldGraphIsSmoothAndPaysItsOwnNonstationaryMaximalEquationThroughoutItsTrueRegularRimRoom
import C30RTod6TheActualTimelikeVerticalReaderPaysTheInverseSpatialConormalScreenAndItsFourUniformFiniteMaximalJetPricesInTheVerySameLorentzMetric

namespace EMClassification.Tod4
open Set Filter Function Metric MeasureTheory TopologicalSpace Matrix C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

/-- The genuine odd placement of the old positive physical graph is
smooth on a full signed room. Its convex physical chamber, all genuine
nonstationary weak tests and the elliptic symbol are products of the
same metric and measured first jet. The positive half and the zero
trace are not changed. -/
theorem c30rTod5_the_same_positive_physical_old_graph_extends_smoothly_and_satisfies_its_true_nonstationary_maximal_equation_in_the_actual_signed_room
    (G:Cov2)(W:Set E)(Wo:IsOpen W)(gC:∀i j,ContDiffOn ℝ ∞ (fun p=>G p i j) W)
    (gd:∀p∈W,(G p).det<0)(gs:∀p∈W,(G p).transpose=G p)
    (lor:∀p∈W,∃J:E≃L[ℝ]E,∀a b,actualFillingPair4 (G p) a b=graphMinkowskiPair (J a) (J b))
    (refl:actualGraphFaceMetricPull G=G)
    (b:V→ℝ)(z:V)(z0:z 0=0)(bz:∀x,x 0=0→b x=0)
    (zc:actualAxisRepack.symm (0,z)∈W)
    (vt:G (actualAxisRepack.symm (0,z)) 0 0<0)
    (d μ A:ℝ)(dp:0<d)(mp:0<μ)(L:NNReal)
    (hs:ContDiffOn ℝ ∞ b (ball z d∩actualGraphFaceHalf)):
    let u:=actualGraphOddExtension b
    LipschitzOnWith L u (closedBall z d)→
    (∀x∈ball z d,actualGraphFaceJetSpacetime (actualGraphOddJet b x)∈W)→
    (∀x∈closedBall z (d/2),‖(actualGraphFullJetDisplay u x).2.2‖≤A ∧
      μ≤actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay u x))→
    (∀φ:V→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→tsupport φ⊆ball z d∩actualGraphFaceHalf→
      (∫x,stationaryGraphWeakIntegrand
        (fun x i=>actualGraphVerticalFrozenJetFlux G i.succ (actualGraphFullJetDisplay b x))
        (actualGraphVerticalOriginalLowerSource G∘actualGraphFullJetDisplay b) φ x)=0)→
    let F:=fun i:Ix3=>actualGraphVerticalFrozenJetFlux G i.succ
    let S:=actualGraphVerticalOriginalLowerSource G
    ∃r>0,ContDiffOn ℝ ∞ u (ball z r) ∧
      (∀x∈ball z r,actualGraphTiltedWrittenJetResidual F S (actualGraphFullJetDisplay u x) (graphCoreHessian u x)=0) ∧
      (∀x∈ball z r,0≤x 0→u x=b x):=by
  intro u lip inW bd half F S
  let q:=actualAxisRepack.symm (0,z)
  obtain ⟨J,hJ⟩:=lor q zc
  have screen:∀v:E,v 0=0→0≤chartB (fun _=>(G q)⁻¹) 0 v v:=
    c30rTod6_the_actual_timelike_vertical_in_the_original_lorentz_writer_gives_its_own_inverse_conormal_screen
      (G q) (isUnit_iff_ne_zero.mpr (gd q zc).ne) J hJ vt
  have uz:u z=0:=by simp [u,actualGraphOddExtension,z0,bz z z0]
  obtain ⟨r,rp,rd,⟨room⟩⟩:=
    c30rTod5_one_measured_regular_graph_jet_and_its_positive_pressure_pay_one_actual_fixed_compact_elliptic_chamber
      G W Wo gC gd gs lor u z zc screen uz d μ A dp mp L lip bd
  let a:=r/2
  let O:=ball z a
  let K:=closedBall z (a/2)
  let R:=actualGraphFaceReflect
  have ap:0<a:=half_pos rp
  have ad:a≤d:=(half_le_self rp.le).trans rd
  have oom:O⊆ball z d:=ball_subset_ball ad
  have OK:K⊆O:=closedBall_subset_ball (half_lt_self ap)
  have zR:R z=z:=actualGraphFaceReflect_fixes_plane z z0
  have dR(x:V):dist (R x) z=dist x z:=by
    calc
     _=dist (R x) (R z):=congrArg (dist (R x)) zR.symm
     _=dist x z:=R.isometry.dist_eq x z
  have ri:MapsTo R O O:=fun x xO=>mem_ball.mpr ((dR x).symm ▸ mem_ball.mp xO)
  have rk:MapsTo R K K:=fun x xK=>mem_closedBall.mpr ((dR x).symm ▸ mem_closedBall.mp xK)
  have hsO:ContDiffOn ℝ ∞ b (O∩actualGraphFaceHalf):=hs.mono (fun x hx=>⟨oom hx.1,hx.2⟩)
  have po:IsOpen actualGraphFaceHalf:=isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0)
  have bs(x:V)(hx:x∈O)(xp:0<x 0):DifferentiableAt ℝ b x:=
    (hsO.contDiffAt ((isOpen_ball.inter po).mem_nhds ⟨hx,xp⟩)).differentiableAt (by simp)
  have idjet(x:V):actualGraphOddJet b x=actualGraphFullJetDisplay u x:=
    c30rTod5_the_literal_odd_written_jet_is_the_actual_full_first_jet_of_its_own_reflected_height b x
  have jet(x:V)(hx:x∈O):actualGraphOddJet b x∈room.K:=by
    rw [idjet]
    exact room.actual x (ball_subset_closedBall hx)
  obtain ⟨fcont,scont,fd,B,B0,bf,bb⟩:=
    c30rTod5_the_same_positive_physical_half_and_its_measured_native_jet_chamber_supply_all_flux_and_time_source_prices_for_weak_reflection
      G O isOpen_ball ri b hsO room.K room.V room.compact room.sub jet room.smoothFlux room.smoothSource
  have ev:Continuous actualGraphFaceJetSpacetime:=
    actualAxisRepack.symm.continuous.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)
  have metrics(x:V)(hx:x∈O)(hn:x 0≠0):
      let j:=actualGraphOddJet b x
      (∀ᶠ l in 𝓝 j,IsUnit (G (actualGraphFaceJetSpacetime l)).det ∧
        actualGraphFaceMetricPull G (actualGraphFaceJetSpacetime (actualGraphFaceJetReflect l))=
         G (actualGraphFaceJetSpacetime (actualGraphFaceJetReflect l))) ∧
      ∀i:Ix4,DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux G i) j ∧
        DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux G i) (actualGraphFaceJetReflect j):=by
    intro j
    have jw:actualGraphFaceJetSpacetime j∈W:=inW x (oom hx)
    have m:∀ᶠ l in 𝓝 j,actualGraphFaceJetSpacetime l∈W:=ev.continuousAt (Wo.mem_nhds jw)
    have same:=c30rTod5_the_actual_odd_first_jet_reads_both_true_open_halves_without_a_global_half_graph_derivative
      b bz x hn (fun y hy hp=>bs y (hy.elim (fun k=>k.symm ▸ hx) (fun k=>k.symm ▸ ri hx)) hp)
    refine ⟨m.mono (fun l hl=>⟨isUnit_iff_ne_zero.mpr (gd _ hl).ne,congrFun refl _⟩),fun i=>⟨fd x hx i,?_⟩⟩
    change DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux G i) (actualGraphFaceJetReflect (actualGraphOddJet b x))
    rw [←same]
    exact fd (R x) (ri hx) i
  have weakHalf(φ:V→ℝ)(hφ:ContDiff ℝ ∞ φ)(cφ:HasCompactSupport φ)(sφ:tsupport φ⊆O∩actualGraphFaceHalf):
      (∫x,stationaryGraphWeakIntegrand
        (fun x i=>actualGraphVerticalFrozenJetFlux G i.succ (actualGraphFullJetDisplay b x))
        (actualGraphVerticalOriginalLowerSource G∘actualGraphFullJetDisplay b) φ x)=0:=
    half φ hφ cφ (sφ.trans (fun x hx=>⟨oom hx.1,hx.2⟩))
  obtain ⟨fi,si,t⟩:=
    c30rTod5_the_same_true_finite_odd_extension_has_its_original_full_signed_weak_equation_and_all_local_integrable_fluxes
      G O K isOpen_ball (isCompact_closedBall _ _) OK ri rk b bz bs metrics B B0
      (fun i=>fcont i.succ) scont (fun i y hy _=>bf i.succ y (OK hy))
      (fun y hy _=>bb y (OK hy)) weakHalf
  have lips:LipschitzOnWith L u (closedBall z a):=lip.mono (closedBall_subset_closedBall ad)
  have kc:∀x∈closedBall z (a/2),actualGraphFullJetDisplay u x∈room.K:=by
    intro x hx
    rw [←idjet]
    exact jet x (OK hx)
  have weak(ψ:V→ℝ)(ψC:ContDiff ℝ ∞ ψ)(ψs:tsupport ψ⊆ball z (a/2)):
      (∫x,stationaryGraphWeakIntegrand (fun y i=>F i (actualGraphFullJetDisplay u y))
        (fun y=>S (actualGraphFullJetDisplay u y)) ψ x)=0:=
    t ψ ψC (ψs.trans ball_subset_closedBall)
  obtain ⟨δ,δp,us,pde⟩:=
    c30rTod5_the_actual_old_reflected_weak_solution_is_smooth_and_its_actual_nonstationary_maximal_equation_holds_at_the_same_true_face
      u z a room.e ap room.ep L lips F S room.K room.V room.compact room.convex room.V.isOpen
      room.sub kc (fun i=>room.smoothFlux i.succ) room.smoothSource room.elliptic room.symbolSym fi si weak
  exact ⟨δ,δp,us,pde,fun x _ h=>ite_eq_left h⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_positive_physical_old_graph_extends_smoothly_and_satisfies_its_true_nonstationary_maximal_equation_in_the_actual_signed_room
