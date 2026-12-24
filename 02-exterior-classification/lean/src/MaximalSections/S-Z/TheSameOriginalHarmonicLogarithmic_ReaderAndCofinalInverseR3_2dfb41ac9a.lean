import C30RSeatSpin.OriginalPhysicalTheSameOriginalClosedLogRosterSuppliesItsOwnTopologicalCollarBeforeTheTrueFiniteRecutR2
import C30RSeatSpin.OriginalPhysicalTheSameDeepLogarithmicCollarKeepsItsActualFiveDiracPricesAndItsNativeSmoothDepthR2
import C30RSeatSpin.OriginalPhysicalTheSameSolvedOldBookAndItsNarrowMeasuredHarmonicRoomJoinTheActualGaussAndRawEndProofsWithoutOldEnergy

/-! The AF collar in the measured Dirac double comes from the already
registered original log chart. Its unshifted scalar is smooth in the
actual chosen Gauss atlas and its full cofinal inverse uses the same
harmonic end or its original radius-preserving Hodge reflection. -/
namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace MeasureTheory
open Tod3.SpinClifford Tod3.SpinEnd Tod3.PairedGeometry Tod3.SpinObstruction Tod3.SpinObstruction.C30RSeatSpin
open Tod3.C30RSeatFlux Tod3.Recovery Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000

universe u
variable {Q I:Type*}[TopologicalSpace Q][ChartedSpace SpaceModel Q]
  [MeasurableSpace Q][BorelSpace Q][Nonempty Q][SecondCountableTopology Q]
local notation "V" => SpaceModel

theorem c30rTod5_the_original_harmonic_log_collar_has_its_own_literal_unshifted_native_clock_and_the_same_cofinal_Gauss_harmonic_inverse
    (C:ActualGraphNativeLogClockCollars Q I)(i:I)
    (l:OpenPartialHomeomorph Q (ℝ×(ULift.{u} ActualEndUnitSphere)))(a:ℝ)(targetL:l.target=Ioi a×ˢ(univ:Set (ULift.{u} ActualEndUnitSphere)))
    (room:(C.room i:Set Q)=l.source)(depth:C.depth i=fun q=>(l q).1)
    (eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (sameSource:l.source=eAF.source)(sameReader:∀q,l q=((eAF q).1,ULift.up (eAF q).2))
    (k eOld:OpenPartialHomeomorph Q V)(r:ℝ)(rp:0<r)
    (oldSource:eOld.source=(C.room i:Set Q))(oldTarget:eOld.target={y:V|r<‖y‖})
    (literal:(eOld:Q→V)=(k:Q→V))
    (radial:∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖)
    (ks:ContMDiffOn CutModel NativeSpaceModel ∞ eOld eOld.source)
    (A₀:ActualSpatialMetricAtlas Q)(o:Q)
    (view:A₀.chart o=eOld∨A₀.chart o=knActualReflectedPhysicalOrbitChart eOld)
    (inv:∀q,ContMDiffOn CutModel CutModel ∞ (A₀.chart q).symm (A₀.chart q).target):
    ∃ A:ActualTopologicalProductCollar Q (ULift.{u} ActualEndUnitSphere),
      (∀q:Q,q∈(A.U:Set Q)↔q∈(C.room i:Set Q) ∧ A.lower<C.depth i q) ∧
      EqOn (actualSpinRawOriginalCollarClock A) (C.depth i) (A.U:Set Q) ∧
      (letI:ChartedSpace V Q:=A₀.actualSamePhysicalChartedSpace
       ContMDiffOn CutModel RModel ∞ (actualSpinRawOriginalCollarClock A) (A.U:Set Q)) ∧
      (∀q∈(A.U:Set Q),q∈(A₀.chart o).source ∧
         actualSpinRawOriginalCollarClock A q=Real.log ‖(A₀.chart o) q‖) ∧
      (∃R:ℝ,0≤R ∧ ∀y:V,R≤‖y‖→
         y∈(A₀.chart o).target ∧ (A₀.chart o).symm y∈(A.U:Set Q)) ∧
      (∀q:A.U,(A.coordinates q).1=(l q.val).2):=by
  let b:=max (C.start i) a
  have lb:∀s>b,∀y:(ULift.{u} ActualEndUnitSphere),(s,y)∈l.target:=by
    intro s hs y
    rw [targetL]
    exact ⟨(le_max_right _ _).trans_lt hs,mem_univ _⟩
  obtain ⟨A,lower,domain,coords⟩:=
    c30rTod2_the_same_original_closed_log_roster_itself_pays_the_topological_collar_before_its_final_regular_recut
      C i l b (le_max_left _ _) room depth lb
  have shape(q:Q):q∈(A.U:Set Q)↔q∈(C.room i:Set Q)∧A.lower<C.depth i q:=by
    rw [lower,room,depth]
    exact domain q
  have raw:EqOn (actualSpinRawOriginalCollarClock A) (C.depth i) (A.U:Set Q):=by
    intro q h
    exact (actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate A q h).trans
      (((coords ⟨q,h⟩).2).trans (congrFun depth q).symm)
  have read(q:Q)(h:q∈(C.room i:Set Q)):C.depth i q=Real.log ‖eOld q‖:=by
    have haf:q∈eAF.source:=(room.trans sameSource) ▸ h
    calc
      C.depth i q=(l q).1:=congrFun depth q
      _=(eAF q).1:=congrArg Prod.fst (sameReader q)
      _=Real.log ‖k q‖:=radial q haf
      _=Real.log ‖eOld q‖:=congrArg (fun y:V=>Real.log ‖y‖) (congrFun literal q).symm
  have es(q:Q)(hq:q∈(A.U:Set Q)):q∈eOld.source:=oldSource.symm ▸ (((shape q).mp hq).1)
  have eSmooth:ContMDiffOn CutModel RModel ∞ (fun q=>Real.log ‖eOld q‖) (A.U:Set Q):=by
    intro q hq
    have ps:q∈eOld.source:=es q hq
    have pT:eOld q∈eOld.target:=eOld.map_source ps
    have large:r<‖eOld q‖:=by simpa only [oldTarget,mem_setOf_eq] using pT
    have hp:0<‖eOld q‖:=rp.trans large
    have nz:eOld q≠0:=by
      intro zero
      rw [zero,norm_zero] at hp
      exact (lt_irrefl _ hp)
    have nS:ContDiffAt ℝ ∞ (fun x:V=>‖x‖) (eOld q):=contDiffAt_norm ℝ nz
    have logS:ContDiffAt ℝ ∞ (fun x:V=>Real.log ‖x‖) (eOld q):=nS.log hp.ne'
    exact (logS.contMDiffAt.comp q ((ks q ps).contMDiffAt (eOld.open_source.mem_nhds ps))).contMDiffWithinAt
  have same:EqOn (actualSpinRawOriginalCollarClock A) (fun q=>Real.log ‖eOld q‖) (A.U:Set Q):=
    fun q hq=>(raw hq).trans (read q (((shape q).mp hq).1))
  have native := c30rTod2_the_same_native_log_clock_is_smooth_in_the_actual_marked_physical_gauss_chart
    A₀ inv (A.U:Set Q) A.U.isOpen (actualSpinRawOriginalCollarClock A)
    (fun q=>Real.log ‖eOld q‖) same eSmooth
  let e:=A₀.chart o
  have src:e.source=eOld.source:=by
    rcases view with p|p
    · exact congrArg (fun f:OpenPartialHomeomorph Q V=>f.source) p
    · change (A₀.chart o).source=eOld.source
      rw [p]
      ext q
      change (q∈eOld.source ∧ eOld q∈(univ:Set V))↔q∈eOld.source
      simp only [mem_univ,and_true]
  have normAt (q:Q):‖e q‖=‖eOld q‖:=by
    rcases view with p|p
    · exact congrArg (fun u:OpenPartialHomeomorph Q V=>‖u q‖) p
    · change ‖A₀.chart o q‖=‖eOld q‖
      rw [p]
      exact knActualSpatialDomainHodgeSignIsometry.norm_map (eOld q)
  have tgt(y:V)(hy:r<‖y‖):y∈e.target:=by
    change y∈(A₀.chart o).target
    rcases view with p|p
    · rw [p,oldTarget]
      exact hy
    · rw [p]
      change y∈(univ:Set V) ∧ knActualSpatialDomainSignFlip.symm y∈eOld.target
      refine ⟨mem_univ _,?_⟩
      rw [oldTarget]
      change r<‖knActualSpatialDomainHodgeSignIsometry y‖
      simpa only [LinearIsometryEquiv.norm_map] using hy
  refine ⟨A,shape,raw,native,?_,?_,fun q=>(coords q).1⟩
  · intro q hq
    exact ⟨src.symm ▸ es q hq,(same hq).trans (congrArg Real.log (normAt q).symm)⟩
  · let R:=max (r+1) (Real.exp b+1)
    have s₀:r<R:=(lt_add_one _).trans_le (le_max_left _ _)
    have s₁:Real.exp b<R:=(lt_add_one _).trans_le (le_max_right _ _)
    refine ⟨R,(rp.trans s₀).le,?_⟩
    intro y hy
    have yt:y∈e.target:=tgt y (s₀.trans_le hy)
    let q:=e.symm y
    have qR:q∈(C.room i:Set Q):=oldSource ▸ (src ▸ e.map_target yt)
    have rn:‖eOld q‖=‖y‖:=(normAt q).symm.trans (congrArg norm (e.right_inv yt))
    have bL:b<Real.log ‖y‖:=(Real.lt_log_iff_exp_lt (rp.trans (s₀.trans_le hy))).mpr (s₁.trans_le hy)
    refine ⟨yt,(shape q).mpr ⟨qR,?_⟩⟩
    rw [lower,read q qR,rn]
    exact bL

#print axioms c30rTod5_the_original_harmonic_log_collar_has_its_own_literal_unshifted_native_clock_and_the_same_cofinal_Gauss_harmonic_inverse
end
end EMClassification.Tod4
