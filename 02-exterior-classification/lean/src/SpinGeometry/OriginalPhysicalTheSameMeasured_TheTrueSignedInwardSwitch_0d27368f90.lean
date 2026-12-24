import C30RSeatSpin.OriginalPhysicalTheLiteralPositiveQuotientChartApproachesItsOwnMeasuredFiniteSeamThroughOneConnectedRegularHalfR2
import C30RSeatSpin.OriginalPhysicalTheExactFiniteCutoffDifferentialOwnsTheTrueScreenAndItsOriginalFourMixedRowsR2
import C30RSeatSpin.OriginalPhysicalTheSamePositiveFiniteHalfFixesTheActualSeamGramAndItsWholeLocalSignedPositiveRoomR2
import C30RSeatSpin.OriginalPhysicalTheSameActualFiniteGraphSuppliesItsSmoothInwardSwitchFromItsOwnRegularAxisOnBothSidesOfTheOriginalZeroFace

/-! The cutoff and the original positive restriction of a true signed
graph supply the approaches used by both the Gram and switch arguments.
No connected side, positive ambient extension of the spatial Gram,
prescribed seam unit normal, or clock at an omitted spacetime corner is
adjoined. The signed switch reads the unchanged physical pair slot. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology Matrix Tod4 SpinClifford SpinEnd RestHarmonic Recovery ChartCovariance PairedGeometry
open EMClassification.Tod3.SpinEnd.C30RSeatSpin
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6800

theorem the_exact_marked_finite_cut_and_the_same_actual_positive_Gram_give_the_smooth_switch_of_its_literal_original_pair_slot
    {X Q I : Type*} [TopologicalSpace X] [TopologicalSpace Q] [ChartedSpace SpaceModel X]
    {U : Set X} [Nonempty U] (Cut : ActualPhysicalSphericalSeamNormalCover X I U)
    (e : U≃ₜ Q) (A : ActualSpatialMetricAtlas X) (p : X) (i : I) (c : ℝ) (cp : 0<c)
    (O : Set SpaceModel) (oo : IsOpen O) (view : O⊆(A.chart p).target)
    (B : SpaceModel→ChartBilinear) (T K ν : SpaceModel→SpaceTimeModel)
    (dt : SpaceModel→SpaceTimeModel→L[ℝ]ℝ) (J : SpaceModel→SpaceModel→L[ℝ]SpaceTimeModel)
    (Er : SpaceModel→ℂ) (slot : Q→ActualPairSlot)
    (bs : ContDiffOn ℝ ∞ B O) (ts : ContDiffOn ℝ ∞ T O) (ks : ContDiffOn ℝ ∞ K O)
    (js : ContDiffOn ℝ ∞ J O)
    (ar : ContDiffOn ℝ ∞ (fun y=>((1-Er y)/2).re) O)
    (bi : ContDiffOn ℝ ∞ (fun y=>((1-Er y)/2).im) O)
    (w : SpaceModel→ℝ) (odd : ∀z,w (actualGraphFaceReflect z)= -w z)
    (Q0 : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (axes : ∀v : SpaceTimeModel,(Q0 v 0=0 ∧ Q0 v 1=0)↔v 0=0 ∧ v 1=0) :
    let x := A.chart p p
    let k := actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U Cut.originalOpen e (A.chart p)
    let ell := fderiv ℝ (Cut.signed∘(A.chart p).symm) x
    let q := fun y=>1+B y (T y) (T y)
    let d := fun y=>Complex.normSq ((1-Er y)/2)
    let G₀ := fun y=>nativeOriginalEndCylinderRankForm (B y) (T y) (d y)
    let G := fun y=>knActualOriginalSectionTransformedMetricCLM (B y) (T y) (dt y) (d y)
    let h := fun y=>actualNativeFiniteFaceGram (G₀ y) (fun j=>J y (endUnitAxis j))
    x∈O → x 0=0 →
    (∀y∈O,(A.chart p).symm y∈Cut.O i ∧ Cut.t i ((A.chart p).symm y)=c*y 0) →
    DifferentiableAt ℝ w x →
    J x=Q0.toContinuousLinearMap.comp (fderiv ℝ (actualStationaryGraphWrittenInclusion w) x) →
    T x 0=0 → T x 1=0 →
    (∀y∈O,0<q y ∧ 0<((1-Er y)/2).re ∧ B y (K y) (K y)<0 ∧ ∀a b,B y a b=B y b a) →
    (∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v) →
    (∀y∈O∩k.target,h y=A.metric p y) →
    (∀y∈O∩k.target,dt y (T y)=1 ∧ ∀v,dt y (J y v)=0) →
    (∀y∈O∩k.target,G y (ν y) (ν y)= -1 ∧ (∀v,G y (ν y) (J y v)=0) ∧
      0< -(G y (ν y) (T y))) →
    (∀y∈O∩k.target,(slot (k.symm y)).n= -(G y (ν y) (T y)) ∧
      (slot (k.symm y)).p= -(knActualReducedErnstValueAt (Er y)).re) →
    h x=A.metric p x ∧ (∀v,ell v=c*v 0) ∧
    ∃ (W : Set SpaceModel) (N t : SpaceModel→ℝ),IsOpen W ∧ x∈W ∧ W⊆O ∧
      ContDiffOn ℝ ∞ N W ∧ ContDiffOn ℝ ∞ t W ∧ N x=0 ∧ t x=0 ∧
      (∀y∈W,∀v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v) ∧
      (∀y∈W∩k.target,N y= -(G y (ν y) (T y)) ∧ t y=(slot (k.symm y)).t) ∧
      ∀v : SpaceModel,B x (T x) (J x v)/q x=(q x/d x)*G₀ x (T x) (J x v) := by
  intro x k ell q d G₀ G h xo xz written dw jx t0 t1 good pos read clock current physicalSlot
  let κ0 := A.chart p
  have localHalf (V : Set SpaceModel) (vo : IsOpen V) (vx : x∈V) (vO : V⊆O) :
      ∃ r>0,Metric.ball x r⊆V ∧
        IsPreconnected (Metric.ball x r∩k.target) ∧ x∈closure (Metric.ball x r∩k.target) := by
    obtain ⟨_,_,r,rp,sub,hh⟩ :=
      the_same_literal_positive_quotient_chart_has_the_connected_original_regular_half_and_approaches_its_true_zero_cut
        Cut i e κ0 x xz c cp V vo vx (vO.trans view) (fun y hy=>written y (vO hy))
    obtain ⟨_,conn,clos,_⟩ := hh r rp le_rfl
    exact ⟨r,rp,sub,conn,clos⟩
  have ds : ContDiffOn ℝ ∞ d O := by
    simp only [d,Complex.normSq_apply]
    exact (ar.mul ar).add (bi.mul bi)
  obtain ⟨r,rp,ro,_,cl⟩ := localHalf O oo xo Subset.rfl
  have rsize : Metric.ball x r∩k.target⊆O := fun _ hy=>ro hy.1
  obtain ⟨gram0,V,vo,vx,sub,gram⟩ :=
    the_actual_positive_finite_half_fixes_its_clock_free_Gram_at_the_same_measured_seam_and_on_a_whole_locally_positive_two_sided_room
      (A:=A) p O (Metric.ball x r∩k.target) oo rsize view x xo cl B T J d bs ts js ds pos
      (fun y hy=>(good y hy).1.ne') (fun y hy=>read y ⟨rsize hy,hy.2⟩)
  obtain ⟨s,sp,sv,pc,xc⟩ := localHalf V vo vx sub
  let L := Metric.ball x s
  let P := L∩k.target
  have Lsub : L⊆O := sv.trans sub
  have Lopen : IsOpen L := Metric.isOpen_ball
  have Lx : x∈L := Metric.mem_ball_self sp
  have lift (y : SpaceModel) (hy : y∈P) : y∈O∩k.target := ⟨Lsub hy.1,hy.2⟩
  obtain ⟨ellR,ell0⟩ :=
    the_same_original_finite_cutoff_differential_is_exactly_its_actual_scaled_native_radial_covector
      Cut i κ0 x xz c cp O oo xo written
  obtain ⟨W,N,t,wo,wx,wL,Ns,sm,Nzero,tzero,nread,tread,shift⟩ :=
    the_same_original_signed_finite_graph_pays_the_true_positive_switch_and_its_zero_trace_from_its_own_regular_axis_without_a_given_normal_or_a_virtual_Killing_clock
      L P Lopen inter_subset_left pc x Lx xc xz B T K ν dt J Er (bs.mono Lsub) (ts.mono Lsub)
      (ks.mono Lsub) (js.mono Lsub) (ar.mono Lsub) (bi.mono Lsub) w odd dw Q0 axes jx ell ell0 t0 t1
      (fun y hy=>good y (Lsub hy)) (fun y hy=>gram y (sv hy))
      (fun y hy=>clock y (lift y hy)) (fun y hy=>current y (lift y hy))
  refine ⟨gram0,ellR,W,N,t,wo,wx,wL.trans Lsub,Ns,sm,Nzero,tzero,?_,?_,shift⟩
  · exact fun y hy=>gram y (sv (wL hy))
  · intro y hy
    have yp : y∈W∩P := ⟨hy.1,wL hy.1,hy.2⟩
    obtain ⟨sn,se⟩ := physicalSlot y (lift y yp.2)
    exact ⟨nread y yp,tread y yp (slot (k.symm y)) sn se⟩

#print axioms the_exact_marked_finite_cut_and_the_same_actual_positive_Gram_give_the_smooth_switch_of_its_literal_original_pair_slot
end
end EMClassification.Tod3.C30RSeatFlux
