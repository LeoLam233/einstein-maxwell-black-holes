import integration_tod3.StationaryActualCanonicalResidualDerivative

/-! C30R local rotation off shell: re-export the precise original
Maxwell and Ernst chart data **without** an Einstein equation, and
derive on those same fields the homogeneous physical Einstein
residual equation. This is used in reverse in the KN realization. -/
namespace EMClassification.Tod3.StationaryTransform
open Set Filter StationaryRicci Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

structure ActualOffShellRotationChart (Ω : Set SpaceTimeModel) (g : Cov2)
    (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two) : Prop where
  ernst : ActualErnstPrimitiveBox Ω g E H
  gSmooth : ∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) Ω
  gStationary : ∀ i j,translationInvariantOn (eAxis 0) (fun y=>g y i j) Ω
  gSymm : ∀ y,(g y).transpose=g y
  gNeg : ∀ y∈Ω,(g y).det<0
  phiSmooth : ContDiffOn ℝ ∞ Φ Ω
  FSmooth : ∀ i j,ContDiffOn ℝ ∞ (fun y=>F y i j) Ω
  Fskew : ∀ y∈Ω,skew (F y)
  Fdual : ∀ y∈Ω,IsWrittenSelfDual g F y
  Fclosed : ∀ y∈Ω,dTwo (dChartTwo F y)=0
  Fcontract : ∀ y∈Ω,iTwo (realToComplexSlot stationTime) (F y)=chartPotentialOne Φ y
  fErnst : ∀ y∈Ω,stationaryNorm (g y) stationTime=1-2*(originalU E y).re+Complex.normSq (Φ y)
  correctedKilling : ∀ y∈Ω,∀ i j,(H y i j+2*star (Φ y)*F y i j).re=
    writtenZetaExterior (writtenStationaryY g) y i j

theorem actual_off_shell_canonical_Maxwell_read_at
    (Ω : Set SpaceTimeModel) (g : Cov2) (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (P : ActualOffShellRotationChart Ω g E Φ F H) (W : CanonicalRotationPrimitive Ω (originalU E) H)
    (t : ℝ) (x : SpaceTimeModel) (hx : x∈Ω) (hχ : chiAngle (originalU E x) t≠0) :
    let U := originalU E
    let χ := fun y=>chiAngle (U y) t
    let V₂ := manuscriptV₂ E (sinAngle t)
    let g' := registeredAngleMetric g U W.angle t
    let P₁ := registeredAngleFirst U Φ F H W.angle t
    let P₂ := registeredAngleSecond U H W.angle t
    ((∀ i j,DifferentiableAt ℝ (fun y=>P₁ y i j) x) ∧
      dTwo (dChartTwo P₁ x)=0 ∧ IsWrittenSelfDual g' P₁ x ∧
      iTwo (realToComplexSlot stationTime) (P₁ x)=chartPotentialOne (fun y=>Φ y/χ y) x) ∧
    ((∀ i j,DifferentiableAt ℝ (fun y=>P₂ y i j) x) ∧
      dTwo (dChartTwo P₂ x)=0 ∧ IsWrittenSelfDual g' P₂ x ∧
      iTwo (realToComplexSlot stationTime) (P₂ x)=chartPotentialOne (fun y=>V₂ y/χ y) x) := by
  let O := P.ernst.isOpen
  obtain ⟨J,hJ,hMet⟩ := P.ernst.frame x hx
  have read := fun y hy=>actual_canonical_primitive_reads Ω (originalU E) H O W y hy
  exact actual_registered_pair_Maxwell_from_original Ω O g E Φ F H W.angle t x hx hχ J hJ hMet
    (fun y hy=>((P.ernst.ernstSmooth y hy).contDiffAt (O.mem_nhds hy)).of_le (by simp))
    (fun y hy=>((P.phiSmooth y hy).contDiffAt (O.mem_nhds hy)).of_le (by simp))
    (fun y hy i=>(read y hy).2.2.1 t i) (fun y hy=>(read y hy).1 t)
    (fun y hy=>(read y hy).2.2.2.2.1 t) P.gNeg
    (fun i j=>((P.FSmooth i j x hx).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp))
    (fun i j=>((P.ernst.Hsmooth i j x hx).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp))
    P.Fskew P.ernst.Hskew P.Fdual P.ernst.Hdual (P.Fclosed x hx) (P.ernst.Hclosed x hx)
    P.Fcontract P.ernst.Hcontract

theorem actual_off_shell_canonical_rotation_frame
    (Ω : Set SpaceTimeModel) (g : Cov2) (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (P : ActualOffShellRotationChart Ω g E Φ F H) (W : CanonicalRotationPrimitive Ω (originalU E) H)
    (t : ℝ) (x : SpaceTimeModel) (hx : x∈Ω) (hχ : chiAngle (originalU E x) t≠0) :
    let p := registeredAngleMetric g (originalU E) W.angle
    (p t x).det<0 ∧ ∃ J : R4,IsUnit J.det ∧ p t x=J.transpose*ηLorentzFour*J := by
  let U := originalU E
  let p := registeredAngleMetric g U W.angle
  let D := registeredAngleD U t x
  have d0 : 0<D := Complex.normSq_pos.mpr hχ
  obtain ⟨J,hJ,hJg⟩ := P.ernst.frame x hx
  have hn : (∑ i,stationTime i*W.angle t x i)=1-D := by
    simpa [stationTime,ite_mul] using
      (actual_canonical_primitive_reads Ω U H P.ernst.isOpen W x hx).1 t
  have hRank := actual_registered_rank_Lorentz_frame (g x) J stationTime (W.angle t x) D hJ hJg d0 hn
  refine ⟨?_,_,hRank.1,hRank.2⟩
  change (actualRankMetric (g x) stationTime (W.angle t x) D).det<0
  rw [actual_rank_metric_det _ _ _ _ d0.ne' hn]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos d0) (P.gNeg x hx)

set_option maxHeartbeats 1200000 in
theorem actual_off_shell_canonical_residual_derivative
    (Ω : Set SpaceTimeModel) (g : Cov2) (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (P : ActualOffShellRotationChart Ω g E Φ F H) (W : CanonicalRotationPrimitive Ω (originalU E) H)
    (t : ℝ) (x : SpaceTimeModel) (hx : x∈Ω) (hχ : chiAngle (originalU E x) t≠0) :
    let U := originalU E
    let w := W.angle
    let p := registeredAngleMetric g U w
    let P₁ := fun θ=>registeredAngleFirst U Φ F H w θ x
    let P₂ := fun θ=>registeredAngleSecond U H w θ x
    let ζ := actualAngleZetaField (registeredAngleD U) w t
    MatrixAngleDeriv (trueWrittenAngleResidual p P₁ P₂ x)
      (rankSymmetricReply (ζ x) (trueWrittenAngleResidual p P₁ P₂ x t)) t := by
  let U := originalU E
  let w := W.angle
  let D := registeredAngleD U
  let p := registeredAngleMetric g U w
  let K := registeredMovedKilling g U Φ F H w t
  let ζ := actualAngleZetaField D w t
  let P₁ := fun θ=>registeredAngleFirst U Φ F H w θ
  let P₂ := fun θ=>registeredAngleSecond U H w θ
  let O := Ω∩{y | chiAngle (U y) t≠0}
  let openΩ := P.ernst.isOpen
  have hUS := actual_originalU_smooth_on Ω E P.ernst.ernstSmooth
  have hU (y : SpaceTimeModel) (hy : y∈Ω) : ContDiffAt ℝ ∞ U y :=
    (hUS y hy).contDiffAt (openΩ.mem_nhds hy)
  have dU (y : SpaceTimeModel) (hy : y∈Ω) := (hU y hy).differentiableAt (by simp : (∞:ℕ∞ω)≠0)
  have US : translationInvariantOn (eAxis 0) U Ω := by
    intro r y hy hz
    unfold U originalU
    rw [P.ernst.ernstStationary r y hy hz]
  have wRead (y : SpaceTimeModel) (hy : y∈Ω) := actual_canonical_primitive_reads Ω U H openΩ W y hy
  have norm (y : SpaceTimeModel) (hy : y∈Ω) (u : ℝ) : w u y 0=1-D u y := (wRead y hy).1 u
  have dW (u : ℝ) (y : SpaceTimeModel) (hy : y∈Ω) (i : Ix) :
      DifferentiableAt ℝ (fun z=>w u z i) y := (wRead y hy).2.2.1 u i
  have fW (u : ℝ) (y : SpaceTimeModel) (hy : y∈Ω) (i : Ix) :
      DifferentiableAt ℝ (fun z=>w z y i) u := (wRead y hy).2.2.2.1 u i
  have dG (y : SpaceTimeModel) (hy : y∈Ω) (i j : Ix) :
      DifferentiableAt ℝ (fun z=>g z i j) y :=
    ((P.gSmooth i j y hy).contDiffAt (openΩ.mem_nhds hy)).differentiableAt (by simp)
  have statG (i j : Ix) : chartPartial (fun z=>g z i j) x 0=0 :=
    actual_translationInvariant_direction_zero _ _ Ω openΩ (P.gStationary i j)
      (fun y hy=>(dG y hy i j).differentiableWithinAt) x hx
  have statW (i : Ix) : chartOnePartial (w t) x 0 i=0 :=
    actual_translationInvariant_direction_zero _ _ Ω openΩ (W.stationary (Real.cos t) i)
      (fun y hy=>(dW t y hy i).differentiableWithinAt) x hx
  have eΩ : ∀ᶠ y in 𝓝 x,y∈Ω := openΩ.mem_nhds hx
  have Kread : ∀ i j,(K x i j).re=writtenZetaExterior (writtenStationaryY (p t)) x i j :=
    actual_registered_movedKilling_read g U Φ F H w t x hχ
      (eΩ.mono (fun y hy=>norm y hy t)) (dG x hx) (dU x hx) (dW t x hx)
      statG statW ((wRead x hx).2.2.2.2.1 t |>.trans (actual_primitiveTheta_as_angle U H t x))
      (P.correctedKilling x hx)
  have Kdual : IsWrittenSelfDual (p t) K x :=
    actual_registered_movedKilling_selfDual g U Φ F H w t x hχ (norm x hx t) (P.gNeg x hx)
      (P.Fdual x hx) (P.ernst.Hdual x hx)
  have Kinner : skew (registeredAngleKillingCombo g U Φ F H t x) := by
    intro i j
    unfold registeredAngleKillingCombo writtenAngleKillingCombo gAngle rotatedG
    rw [P.Fskew x hx i j,P.ernst.Hskew x hx i j]
    ring
  have Kskew : skew (K x) := by
    unfold K registeredMovedKilling rankUnscaledField
    exact actual_complexPull_alternating
      (fun a i=>(actualRankA stationTime (w t x) (D t x) a i:ℂ)) (registeredAngleKillingCombo g U Φ F H t x) Kinner
  have hf (y : SpaceTimeModel) (hy : y∈Ω) (hyχ : chiAngle (U y) t≠0) :=
    actual_off_shell_canonical_Maxwell_read_at Ω g E Φ F H P W t y hy hyχ
  have aB : ∀ i j,writtenZetaExterior ζ x i j=2*(P₂ t x i j).re :=
    actual_canonical_angle_B_read U H W.zero W.half Ω openΩ t x hx hχ hU
      W.zeroSmooth W.halfSmooth W.stationary W.normal W.curl
  have mB : ∀ i j k,exteriorDerivative (hodgeTwo (p t) (writtenZetaExterior ζ)) x i j k=0 :=
    actual_canonical_B_coclosed g U H W.zero W.half Ω openΩ t x hx hχ hU
      W.zeroSmooth W.halfSmooth W.stationary W.normal W.curl
      ⟨(hf x hx hχ).2.1,(hf x hx hχ).2.2.1,fun y hy h=>(hf y hy h).2.2.2.1⟩
  have hQ := actualMatrix_inverse_coefficient_contDiffOn Ω g P.gSmooth
    (fun y hy=>(P.gNeg y hy).ne)
  have hw := (wRead x hx).2.2.2.2.2
  have hRic := actual_registered_angular_Ricci_producer g U W.parameter Ω openΩ hU
    P.gSmooth hQ P.gNeg P.gSymm hw W.normal P.gStationary US
      (fun u i=>W.stationary (Real.cos u) i) t x hx hχ mB
  have regular := actual_registered_regular_domain g U w Ω openΩ t dU P.gNeg (fun y hy=>norm y hy t)
  have hO : IsOpen O := regular.1
  have xO : x∈O := ⟨hx,hχ⟩
  have ps (y : SpaceTimeModel) (hy : y∈O) (i j : Ix) : ContDiffAt ℝ ∞ (fun z=>p t z i j) y :=
    ((actual_registered_joint_metric_connection g U W.parameter Ω openΩ hU P.gSmooth hQ
      (fun z hz=>isUnit_iff_ne_zero.mpr (P.gNeg z hz).ne) hw W.normal t y hy.1 hy.2).1 i j).comp y
      (contDiff_const.prodMk contDiff_id).contDiffAt
  have sym (y : SpaceTimeModel) : (p t y).transpose=p t y :=
    actual_registered_metric_symmetry g U w P.gSymm t y
  have geom : MetricConnectionAt (p t) x := actual_genericChartMetricConnectionAt (p t) O hO
    (fun i j y hy=>(ps y hy i j).contDiffWithinAt) (fun y i j=>congrArg (fun R : R4=>R j i) (sym y))
    (fun y hy=>(regular.2 y hy).ne) x xO
  have sP (i j : Ix) : writtenPartialMatrix (p t) x 0 i j=0 := by
    have h := (actual_registered_metric_stationary g U w Ω t P.gStationary US (W.stationary (Real.cos t))).2 i j
    exact actual_translationInvariant_direction_zero _ _ O hO (fun r y hy hz=>h r y hy.1 hz.1)
      (fun y hy=>((ps y hy i j).differentiableAt (by simp)).differentiableWithinAt) x xO
  have hK := actual_writtenStationaryGradY_skew (p t) x geom sP
  obtain ⟨neg,J,hJ,hMet⟩ := actual_off_shell_canonical_rotation_frame Ω g E Φ F H P W t x hx hχ
  have qSk := (actual_registered_angle_alternating U Φ F H w t x (P.Fskew x hx) (P.ernst.Hskew x hx)).2
  have newRic := actual_angular_Ricci_fit_second_physical_source p t x ζ geom hK (K x) (P₂ t x) J 1 (Or.inl rfl)
    hJ hMet (isUnit_iff_ne_zero.mpr neg.ne) Kskew qSk
    (actual_writtenHodge_as_physicalPoint (p t) K x Kdual.1)
    (actual_writtenHodge_as_physicalPoint (p t) (P₂ t) x (hf x hx hχ).2.2.2.1.1) Kread aB hRic
  obtain ⟨J₀,hJ₀,hMet₀⟩ := P.ernst.frame x hx
  have newStress := actual_registered_raw_stress_angle g U Φ F H w t x J₀ hJ₀ hMet₀
      (P.gNeg x hx) (P.fErnst x hx) hχ (Filter.Eventually.of_forall (norm x hx))
      (fW t x hx) (P.Fskew x hx) (P.ernst.Hskew x hx) (P.Fdual x hx) (P.ernst.Hdual x hx)
  exact actual_same_chart_Ricci_Maxwell_residual p t x (fun u=>P₁ u x) (fun u=>P₂ u x)
    (K x) ζ (sym x) newRic newStress

#print axioms actual_off_shell_canonical_Maxwell_read_at
#print axioms actual_off_shell_canonical_rotation_frame
#print axioms actual_off_shell_canonical_residual_derivative
end
end EMClassification.Tod3.StationaryTransform
