import C30RLead14AffineSameGermR3
import C30RLead14StationaryProjectionR2
import C30RLead14PhysicalVerticalPressureR2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap TopologicalSpace
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem c30rLead14_true_tilted_written_slope_at_the_graph (w : SpaceModel→ℝ) (x : SpaceModel) :
    actualGraphVerticalPhysicalSlope w (actualGraphTiltedRepackImmersion w x)=
      (fun i=>fderiv ℝ w x (endUnitAxis i)) := by
  funext i
  change horizonWrittenDualVector
    (fderiv ℝ w (actualAxisRepack (actualAxisRepack.symm (w x,x))).2) i=_
  rw [actualAxisRepack.apply_symm_apply]
  exact actualGraph_same_regraph_actual_slope_in_Appendix_axis w x i

theorem c30rLead14_true_tilted_pressure_is_the_actual_full_jet_read
    (G : Cov2) (w : SpaceModel→ℝ) (x : SpaceModel) :
    stationaryGraphPressure G (actualGraphVerticalPhysicalSlope w) (actualGraphTiltedRepackImmersion w x)=
      actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay w x) := by
  unfold actualGraphNativeFullJetPressure actualGraphNativeFullJetEvent actualGraphFullJetDisplay
    actualGraphTiltedRepackImmersion actualGraphVerticalPhysicalSlope stationaryGraphPressure
  simp only [ContinuousLinearEquiv.apply_symm_apply]

set_option maxHeartbeats 0 in
set_option maxRecDepth 3200 in
/-- On the real affine regraph of the same original maximal graph,
the actual computed tilted normal, pressure, lapse and maximal trace
are those of the identical old immersion. This connects the
prelimit graphs to R11 without postulating their regraphed equation. -/
theorem c30rLead14_same_real_affine_tilt_preserves_normal_lapse_and_maximal_trace
    (G : Cov2) (v : SpaceModel) (u w : SpaceModel→ℝ)
    (O : Set SpaceModel) (Oo : IsOpen O) (x : SpaceModel) (X : x∈O)
    (wS : ContDiffOn ℝ 2 w O)
    (uC : ContDiffAt ℝ 2 u (c30rLead14TrueTiltSpaceProjection v w x))
    (roots : ∀ y∈O,w y=u (c30rLead14TrueTiltSpaceProjection v w y))
    (S : ∀ z i l,G z i l=G z l i)
    (Gnear : ∀ᶠ q in 𝓝 (actualGraphTiltedRepackImmersion u (c30rLead14TrueTiltSpaceProjection v w x)),
      MetricConnectionAt G q)
    (jet : MetricJetAt G (actualGraphTiltedRepackImmersion u (c30rLead14TrueTiltSpaceProjection v w x)))
    (det : (G (actualGraphTiltedRepackImmersion u (c30rLead14TrueTiltSpaceProjection v w x))).det<0)
    (p0 : 0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope u)
      (actualGraphTiltedRepackImmersion u (c30rLead14TrueTiltSpaceProjection v w x)))
    (L : ℝ) (L0 : 0<L)
    (W : 0< -chartB G (actualGraphTiltedRepackImmersion u (c30rLead14TrueTiltSpaceProjection v w x))
      (stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope u)
        (actualGraphTiltedRepackImmersion u (c30rLead14TrueTiltSpaceProjection v w x)))
      (actualAxisRepack.symm (1,v)))
    (W₁ : -chartB G (actualGraphTiltedRepackImmersion u (c30rLead14TrueTiltSpaceProjection v w x))
      (stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope u)
        (actualGraphTiltedRepackImmersion u (c30rLead14TrueTiltSpaceProjection v w x)))
      (actualAxisRepack.symm (1,v))≤L) :
    let A := c30rLead14TiltWritten v
    let P := c30rLead14TrueTiltSpaceProjection v w
    let G' := nullFluxBoxMetric G 0 A
    let j := actualGraphTiltedRepackImmersion u
    let j' := actualGraphTiltedRepackImmersion w
    let n := stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope u) ∘ j
    let n' := stationaryGraphNormalCoord G' (actualGraphVerticalPhysicalSlope w) ∘ j'
    MetricJetAt G' (j' x) →
    IsUnit (G' (j' x)).det →
    (G' (j' x)).transpose=G' (j' x) →
    IsUnit (actualGraphImmersionNativeH G j (P x)).det →
    actualGraphImmersionMaximalGauge G j n (P x)=0 →
    (L⁻¹)^2≤actualGraphNativeFullJetPressure G' (actualGraphFullJetDisplay w x) ∧
    A (n' x)=n (P x) ∧
    -chartB G' (j' x) (n' x) (actualGraphAffineTiltedKillingColumn v)=
      -chartB G (j (P x)) (n (P x)) (eAxis 0) ∧
    actualGraphImmersionMaximalGauge G' j' n' x=0 := by
  intro A P G' j j' n n' newJet newDet newSym hdet max
  let θ := (c30rLead14TiltLinear v).toContinuousLinearEquiv
  let D := (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp θ.toContinuousLinearMap
  let F (q : ℝ×SpaceModel) := q.1-u (D q)
  let no := n (P x)
  let nn := A.symm no
  let m : SpaceModel→SpaceTimeModel := A.symm∘n∘P
  let q := j' x
  let q0 := j (P x)
  have atw := wS.contDiffAt (Oo.mem_nhds X)
  have wd := atw.differentiableAt (by decide)
  have ud := uC.differentiableAt (by decide)
  have Dread (a : ℝ×SpaceModel) : D a=a.2+a.1 • v := rfl
  have dAt : D (w x,x)=P x := rfl
  have fu : DifferentiableAt ℝ u (D (w x,x)) := ud
  have Fd : HasFDerivAt F
      ((ContinuousLinearMap.fst ℝ ℝ SpaceModel)-(fderiv ℝ u (P x)).comp D) (w x,x) :=
    (ContinuousLinearMap.fst ℝ ℝ SpaceModel).hasFDerivAt.sub
      (fu.hasFDerivAt.comp (w x,x) D.hasFDerivAt)
  have zroots (y : SpaceModel) (Y : y∈O) : F (w y,y)=0 := sub_eq_zero.mpr (roots y Y)
  have germs : w=ᶠ[𝓝 x] (fun y=>u (P y)) := (Oo.eventually_mem X).mono roots
  have Jread : (A∘j')=ᶠ[𝓝 x] (j∘P) :=
    c30rLead14_written_implicit_affine_graph_is_the_same_original_immersion_germ v u w x germs
  have J0 : A q=q0 := Jread.eq_of_nhds
  have Aread (a : ℝ×SpaceModel) : A (actualAxisRepack.symm a)=actualAxisRepack.symm (a.1,D a) := by
    apply actualAxisRepack.injective
    rw [c30rLead14_written_tilt_pays_its_exact_old_time_and_space_columns,
      actualAxisRepack.apply_symm_apply,actualAxisRepack.apply_symm_apply]
    rfl
  have pairs (b a : SpaceTimeModel) : chartB G' q b a=chartB G q0 (A b) (A a) := by
    unfold G'
    rw [nullFluxBoxMetric_bilinear,zero_add,J0]
  have oSym : (G q0).transpose=G q0 := by ext i l; exact S q0 l i
  have oInv : ((G q0)⁻¹).transpose=(G q0)⁻¹ := by rw [Matrix.transpose_nonsing_inv,oSym]
  have oDet : IsUnit (G q0).det := isUnit_iff_ne_zero.mpr det.ne
  let p := actualGraphVerticalPhysicalSlope u
  let r := Real.sqrt (stationaryGraphPressure G p q0)
  have rP : 0<r := Real.sqrt_pos.mpr p0
  have unit : chartB G q0 no no= -1 :=
    actualGraph_written_same_physical_normal_is_unit G p q0 oSym oDet oInv p0
  have Au : A nn=no := A.apply_symm_apply no
  have unit' : chartB G' q nn nn= -1 := by rw [pairs,Au,unit]
  have Gnormal (z : ℝ×SpaceModel) :
      chartB G' q nn (actualAxisRepack.symm z)= -(fderiv ℝ F (w x,x) z)/r := by
    rw [pairs,Au,Aread,Fd.fderiv]
    change chartB G q0 (stationaryGraphNormalCoord G p q0) (actualAxisRepack.symm (z.1,D z))=_
    rw [actualGraph_written_same_physical_normal_lowering G p q0 oSym oDet]
    have peq : p q0=(fun i=>fderiv ℝ u (P x) (endUnitAxis i)) :=
      c30rLead14_true_tilted_written_slope_at_the_graph u (P x)
    rw [peq,c30rLead14_actual_graph_conormal_coordinates_read_native_derivative]
    rfl
  let l := -chartB G' q nn (eAxis 0)
  have lRead : l= -chartB G q0 no (actualAxisRepack.symm (1,v)) := by
    dsimp only [l]
    rw [pairs,Au,c30rLead14_written_tilt_tall_axis_is_the_timelike_old_column]
  have lp : 0<l := lRead ▸ W
  obtain ⟨pressure,endo⟩ := c30rLead14_regraphed_level_and_the_original_normal_pay_its_pressure
    F w O Oo x X wd Fd.differentiableAt zroots G' nn r rP newSym newDet unit' Gnormal lp
  let p' : GraphSlopeField := actualGraphVerticalPhysicalSlope w
  let pfix : GraphSlopeField := fun _ i=>fderiv ℝ w x (endUnitAxis i)
  change stationaryGraphPressure G' pfix q=l⁻¹^2 at pressure
  change stationaryGraphNormalCoord G' pfix q=nn at endo
  have P0 : p' q=pfix q := c30rLead14_true_tilted_written_slope_at_the_graph w x
  have sp : stationaryGraphPressure G' p' q=stationaryGraphPressure G' pfix q := by
    unfold stationaryGraphPressure
    rw [P0]
  have nread : n' x=nn := by
    change stationaryGraphNormalCoord G' p' q=nn
    rw [←endo]
    ext i
    rw [actualFilling_true_normal_same_full_conormal_raised G' p' q i,
      actualFilling_true_normal_same_full_conormal_raised G' pfix q i,sp,P0]
  have hJ : ContDiffAt ℝ 2 j' x := actualAxisRepack.symm.contDiff.contDiffAt.comp x
    (atw.prodMk contDiffAt_id)
  have hP : ContDiffAt ℝ 2 P x := contDiffAt_id.add (atw.smul contDiffAt_const)
  have hOld : ContDiffAt ℝ 2 j (P x) :=
    actualAxisRepack.symm.contDiff.contDiffAt.comp (P x) (uC.prodMk contDiffAt_id)
  have pn : DifferentiableAt ℝ P x := hP.differentiableAt (by decide)
  have pd0 : Tendsto P (𝓝 x) (𝓝 (P x)) := pn.continuousAt.tendsto
  have hn : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ P y ∧ DifferentiableAt ℝ j (P y) := by
    have p := (hP.eventually (by decide)).mono (fun p P=>P.differentiableAt (by decide))
    exact p.and (pd0.eventually ((hOld.eventually (by decide)).mono (fun y Y=>Y.differentiableAt (by decide))))
  have ortho : ∀ y,chartB G q0 no (fderiv ℝ j (P x) y)=0 :=
    (actualGraph_same_tilted_vertical_pressure_pays_the_unit_normal_and_orthogonality_of_the_true_height
      G u (P x) ud oSym oDet oInv p0).2
  have pDet : (actualSpatialJacobian P x).det≠0 :=
    c30rLead14_same_true_implicit_regraph_owns_its_spatial_derivative_unit v u w x wd ud germs
  have nold : A∘m=n∘P := by funext y; exact A.apply_symm_apply _
  have oldmax : actualGraphImmersionMaximalGauge G (j∘P) (n∘P) x=0 :=
    (actualGraph_same_true_maximal_condition_under_spatial_rechart G j n P x Gnear.self_of_nhds
      hOld hP hn ortho hdet.ne_zero pDet).trans max
  have bg : ∀ a b,chartB G (0+A (j' x)) a b=chartB G (0+A (j' x)) b a := by
    rw [zero_add,J0]; exact Gnear.self_of_nhds.symm
  have Gjet : MetricJetAt G (0+A (j' x)) := by rw [zero_add,J0]; exact jet
  have GD : (G (0+A (j' x))).det<0 := by rw [zero_add,J0]; exact det
  have affine := (c30rLead14_true_affine_ambient_return_preserves_the_actual_graph_equation
    G 0 A j' m x hJ S bg Gjet GD newJet).2.2
  have germ : (fun y=>0+A (j' y))=ᶠ[𝓝 x] (j∘P) := by
    simpa only [zero_add,Function.comp_def] using Jread
  have old := (c30rLead14_original_maximal_gauge_is_a_two_jet_of_its_own_germ G
    (fun y=>0+A (j' y)) (j∘P) (A∘m) (n∘P) x germ (congrFun nold x)).trans oldmax
  have new := (c30rLead14_original_maximal_gauge_is_a_two_jet_of_its_own_germ G' j' j' n' m x
    (EventuallyEq.rfl) nread).trans (affine.symm.trans old)
  have press : (L⁻¹)^2≤actualGraphNativeFullJetPressure G' (actualGraphFullJetDisplay w x) := by
    rw [←c30rLead14_true_tilted_pressure_is_the_actual_full_jet_read,sp,pressure]
    exact pow_le_pow_left₀ (inv_nonneg.mpr L0.le) (inv_anti₀ lp (lRead ▸ W₁)) 2
  refine ⟨press,?_,?_,new⟩
  · rw [nread,Au]
  · rw [nread,pairs,Au,c30rLead14_written_tilt_keeps_the_actual_original_Killing_column]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_same_real_affine_tilt_preserves_normal_lapse_and_maximal_trace
