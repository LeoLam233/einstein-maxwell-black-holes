import C30RTod5TheTrueOldCartesianGraphAndItsBufferAutomaticallyPayTheClippedWeakPairAndGradientIntegrabilityOnTheSameAnnulusR4
import C30RTod5TheActualOuterAnnulusNeedsOnlyItsOwnNonpositiveFluxAndNeverRechartsTheStaticPartOfTheFilledMaximalGraph

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric MeasureTheory
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

private theorem c30rTod5_old_outer_actual_dual_axis (D:SpaceModel→L[ℝ]ℝ)(i:Ix3):
    horizonWrittenDualVector D i=D (endUnitAxis i):=by
  unfold horizonWrittenDualVector
  change D ((EuclideanSpace.basisFun (Fin 3) ℝ) i)=D (endUnitAxis i)
  congr 1
  ext j
  simp [EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply,endUnitAxis,eq_comm]

private theorem c30rTod5_old_outer_evaluated_slope_chord (D:SpaceModel→L[ℝ]ℝ):
    actualOuterSlopeChord (horizonWrittenDualVector D) 1=(fun _ i=>D (endUnitAxis i)):=by
  funext w i
  rw [actualOuterSlopeChord,one_mul,c30rTod5_old_outer_actual_dual_axis]

set_option maxHeartbeats 0 in
/-- On the real buffered outer annulus, continuity and integrability
are supplied by the exact same physical metric and the same old
smooth graph. The actual clipped weak test then gives one uniform
absolute height bound without a uniform lower pressure assumption. -/
theorem c30rTod5_the_actual_cartesian_old_ring_uniformly_bounds_its_same_height_from_its_fast_shift_and_its_own_weak_test
    (R R₀ B:ℝ)(Rp:0<R)(R0:1<R₀)(Bp:0<B)
    (O C:Set SpaceModel)(Oo:IsOpen O)(Cc:IsCompact C)
    (w:SpaceModel→ℝ)(wc:Continuous w)(ws:ContDiffOn ℝ ∞ w O)
    (G:Cov2)(z:SpaceModel→SpaceTimeModel)
    (gC:∀i j,ContDiffOn ℝ ∞ (fun y=>G (z y) i j) O)
    (gD:∀y∈O,(G (z y)).det<0)
    (gP:∀y∈O,0<stationaryGraphPressure G (fun _ i=>fderiv ℝ w y (endUnitAxis i)) (z y))
    (base:∀y,‖y‖=R₀→|w y|≤B)
    (A J b m₀ Mt ma K:ℝ)(J0:0≤J)(b0:0<b)(m00:0<m₀)(Mt0:0≤Mt)(ma0:0<ma)(K0:0≤K)(A0:0<A):
    let Q:Set SpaceModel:={y|R₀<‖y‖}∩ball (0:SpaceModel) (2*R)
    let f(y:SpaceModel):=∑i:Ix3,
      fderiv ℝ w y (endUnitAxis i)*
        stationaryGraphSpatialFlux G (fun _ j=>fderiv ℝ w y (endUnitAxis j)) (z y) i
    Q⊆C→C⊆O→
    (∀y∈Q,
      let q:=(G (z y))⁻¹
      let p:=horizonWrittenDualVector (fderiv ℝ w y)
      q.transpose=q ∧
      m₀≤Real.sqrt (-(G (z y)).det) ∧ Real.sqrt (-(G (z y)).det)≤Mt ∧
      0< -q 0 0 ∧ -q 0 0≤A ∧ ma≤Real.sqrt (-q 0 0) ∧
      (∀ i:Ix3,|q i.succ 0|≤K*actualOuterGraphShiftL2Majorant y) ∧
      |-(∑ i:Ix3,q i.succ 0*p i)|≤J*‖p‖ ∧
      b*‖p‖^2≤∑i:Ix3,∑j:Ix3,q i.succ j.succ*p i*p j)→
    (∫y in Q,(if B< |w y| then f y else 0))≤0→
    let M:=max 1 ((A+2*J)/b)
    let D:=A+2*J*M
    let E:=(m₀/Real.sqrt D)*b
    let L:=3*Mt/ma*K
    ∀y∈Q,|w y|≤B+2*(8/(3*((volume : Measure SpaceModel).real (ball (0:SpaceModel) 1))))*
      (M*graphUnitAreaPrice+Real.sqrt graphUnitAreaPrice*(L*Real.sqrt (128*Real.pi)/E)):=by
  intro Q f sub inc slots weak M D E L
  have QO:Q⊆O:=sub.trans inc
  have Qm:MeasurableSet Q:=(isOpen_lt continuous_const continuous_norm).measurableSet.inter measurableSet_ball
  let g:=fun y=>G (z y)
  let p(y:SpaceModel)(i:Ix3):=fderiv ℝ w y (endUnitAxis i)
  have dC:ContinuousOn (fderiv ℝ w) O:=(ws.fderiv_of_isOpen Oo (m:=∞) (by simp)).continuousOn
  have d(i:Ix3):ContinuousOn (fun y=>p y i) O:=
    ((ContinuousLinearMap.apply ℝ ℝ (endUnitAxis i)).continuous).comp_continuousOn dC
  have iw(i j:Ix4):ContinuousOn (fun y=>(g y)⁻¹ i j) O:=
    (actualMatrix_inverse_coefficient_contDiffOn O g gC (fun y hy=>(gD y hy).ne) i j).continuousOn
  have gcθ:ContinuousOn g O:=
    continuousOn_pi.mpr (fun i=>continuousOn_pi.mpr (fun j=>(gC i j).continuousOn))
  have dd:ContinuousOn (fun y=>Real.sqrt (-(g y).det)) O:=
    Real.continuous_sqrt.comp_continuousOn ((by fun_prop : Continuous (fun z:Matrix Ix4 Ix4 ℝ=> -z.det)).comp_continuousOn gcθ)
  have pr:ContinuousOn (fun y=>stationaryGraphPressure G (fun _ i=>p y i) (z y)) O:=by
    change ContinuousOn (fun y=>0-(g y)⁻¹ 0 0+
      2*(∑i:Ix3,(g y)⁻¹ 0 i.succ*p y i)-
      ∑i:Ix3,∑j:Ix3,(g y)⁻¹ i.succ j.succ*p y i*p y j) O
    have F₁:ContinuousOn (fun y=>∑i:Ix3,(g y)⁻¹ 0 i.succ*p y i) O:=
      continuousOn_finset_sum _ (fun i _=>(iw 0 i.succ).mul (d i))
    have F₂:ContinuousOn (fun y=>∑i:Ix3,∑j:Ix3,(g y)⁻¹ i.succ j.succ*p y i*p y j) O:=
      continuousOn_finset_sum _ (fun i _=>continuousOn_finset_sum _ (fun j _=>((iw i.succ j.succ).mul (d i)).mul (d j)))
    exact ((continuousOn_const.sub (iw 0 0)).add (continuousOn_const.mul F₁)).sub F₂
  have flux(i:Ix3):ContinuousOn (fun y=>stationaryGraphSpatialFlux G (fun _ j=>p y j) (z y) i) O:=by
    let d₀:=fun y=>Real.sqrt (stationaryGraphPressure G (fun _ j=>p y j) (z y))
    have divC:ContinuousOn d₀ O:=Real.continuous_sqrt.comp_continuousOn pr
    have dn:∀y∈O,d₀ y≠0:=fun y hy=>(Real.sqrt_pos.mpr (gP y hy)).ne'
    have s:ContinuousOn (fun y=>∑j:Ix3,(g y)⁻¹ i.succ j.succ*p y j) O:=
      continuousOn_finset_sum _ (fun j _=>(iw i.succ j.succ).mul (d j))
    refine (dd.mul ((s.sub (iw i.succ 0)).div divC dn)).congr ?_
    intro y hy
    simpa only [Pi.mul_apply,Pi.div_apply,Pi.sub_apply,mul_div_assoc,d₀,g]
      using stationaryGraphFlux_original_formula G (fun _ j=>p y j) (z y) i (gD y hy)
  have fc:ContinuousOn f O:=continuousOn_finset_sum _ (fun i _=>(d i).mul (flux i))
  have diff(y:SpaceModel)(hy:y∈Q):DifferentiableAt ℝ w y:=
    (ws.contDiffAt (Oo.mem_nhds (QO hy))).differentiableAt (by simp)
  obtain ⟨FI,GI⟩:=
    c30rTod5_the_same_old_cartesian_annular_graph_makes_its_own_clipped_weak_pair_and_gradient_square_integrable
      Q C O sub inc Qm Cc Oo w f B Bp ws.continuousOn fc dC diff
  have D0:0<D:=by
    dsimp only [D]
    exact add_pos_of_pos_of_nonneg A0 (mul_nonneg (mul_nonneg (by norm_num) J0) (zero_le_one.trans (le_max_left _ _)))
  let pair:=fun y=>if B< |w y| then f y else 0
  have pRead(y:SpaceModel)(hy:y∈Q):
      pair y=if B< |w y| then actualOuterNativeGraphFluxPair G (z y) (fderiv ℝ w y)
        (fderiv ℝ (actualOuterSignedHeightTruncation B w) y) else 0:=by
    rw [actualOuterGraph_same_signed_truncation_gradient B Bp w y (diff y hy)]
    by_cases bY:B< |w y|
    · simp only [pair,if_pos bY,actualOuterNativeGraphFluxPair,actualOuterPhysicalFluxPair,
        c30rTod5_old_outer_evaluated_slope_chord,c30rTod5_old_outer_actual_dual_axis,f]
      exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)
    · simp [pair,bY]
  have price(y:SpaceModel)(hy:y∈Q):=
    c30rTod5_the_actual_old_pressure_in_its_own_Cartesian_annulus_with_its_true_nonpositive_weak_flux_has_uniform_height
      R R₀ B Rp R0 Bp w G z (fun _ _=>wc.continuousAt) base A J b m₀ Mt ma K J0 b0 m00 Mt0 ma0 K0
      pair D0 (fun y hy=>by
        obtain ⟨S,X,Y,T,U,W,R,J',B'⟩:=slots y hy
        exact ⟨diff y hy,gD y (QO hy),S,X,Y,T,U,W,R,J',B',by
          rw [c30rTod5_old_outer_evaluated_slope_chord];exact gP y (QO hy)⟩)
      pRead FI GI weak y hy.2 hy.1
  exact price

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_cartesian_old_ring_uniformly_bounds_its_same_height_from_its_fast_shift_and_its_own_weak_test
