import C30RLead14WeightedReservePoint
import C30RTod5OneFixedActualSharpComparisonGraphPaysTheEntireCompactTiltReserveR2
import C30RTod5OneTrueStationaryReferenceTiltControlsTheEntireUnchangedHeightTubeR6

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

/-- A genuine stationary sharp room, with one fixed physical
comparison observer near an orbit. The declared graph angles are
the true finite angles of the same field and comparison clock, not
old-coordinate slopes or prescribed lower Killing lapses. -/
structure C30RTod5SharpCoreComparisonOrbitRoom
    (G : ℝ → Cov2) (t : ℕ → ℝ) (u : ℕ → SpaceModel → ℝ) (s : ℝ) (x : SpaceModel)
    (V₀ : Set SpaceModel) (N : ℕ) where
  J : Set ℝ
  V : Set SpaceModel
  openJ : IsOpen J
  openV : IsOpen V
  sJ : s∈J
  xV : x∈V
  sub : V⊆V₀
  σ : SpaceTimeModel → ℝ
  v : SpaceModel
  a : ℝ
  b : ℝ
  c : ℝ
  L : ℝ
  M : ℝ
  δ : ℝ
  a0 : 0≤a
  M0 : 0≤M
  δ0 : 0<δ
  jet : ∀ i j,ContDiffOn ℝ ∞
    (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j)
    (J×ˢ((fun z : SpaceTimeModel=>(actualAxisRepack z).2) ⁻¹' V))
  real : ∀ t∈J,∀ y∈V,∀ h : ℝ,
    let z := actualAxisRepack.symm (h,y)
    (G t z).det<0 ∧ (G t z).transpose=G t z ∧
      ∃ F : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,chartB (G t) z a b=graphMinkowskiPair (F a) (F b)
  stat : ∀ t∈J,∀ y∈V,∀ h : ℝ,
    G t (actualAxisRepack.symm (0,y))=G t (actualAxisRepack.symm (h,y))
  time : ∀ t∈J,∀ y∈V,∀ h : ℝ,
    let z := actualAxisRepack.symm (h,y)
    let W := actualAxisRepack.symm ((1:ℝ),v)
    chartB (G t) z W W≤ -δ^2 ∧ 0<fderiv ℝ σ z W
  weighted : ∀ n≥N,t n∈J → ∀ y∈V,
    let z := actualGraphTiltedRepackImmersion (u n) y
    let n₀ := stationaryGraphNormalCoord (G (t n)) (actualGraphVerticalPhysicalSlope (u n)) z
    let f := -chartB (G (t n)) z n₀ (graphActualTemporalObserver (G (t n)) σ z)
    ContDiffAt ℝ 3 σ z ∧ C30RLead14OriginalWeightedReserve (G (t n)) σ z a b c L ∧ 0<f ∧ f≤M

/-- In the same true stationary room all tensor and fixed clock
estimates can be paid on one compact parameter/height box before
choosing any finite graph. Its smaller open product supplies the
complete buoy of actual observations required by bad-height
exclusion. The small neighborhood follows from the positive
physical time cone at the one real orbit, not from treating a
closed parameter band as open. -/
theorem c30rTod5_one_real_fixed_comparison_clock_and_original_sharp_family_produce_the_local_bad_height_orbit_room
    (G : ℝ → Cov2) (t : ℕ → ℝ) (u : ℕ → SpaceModel → ℝ) (s : ℝ) (x : SpaceModel)
    (V₀ V : Set SpaceModel) (Vopen : IsOpen V) (Vbase : V⊆V₀) (N : ℕ)
    (U : Set (ℝ×SpaceModel)) (Uo : IsOpen U) (SX : (s,x)∈U)
    (UV : MapsTo Prod.snd U V)
    (w : SpaceModel → ℝ) (wc : ContDiffOn ℝ ∞ w V) (c lo hi B : ℝ) (Bpos : 0≤B)
    (v : SpaceModel) :
    let σ := c30rTod5TrueComparisonClock w c
    let T := actualAxisRepack.symm ((1:ℝ),v)
    let O := (fun z : ℝ×SpaceTimeModel=>(z.1,(actualAxisRepack z.2).2)) ⁻¹' U
    (∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) O)  → 
    (∀ z∈O,(G z.1 z.2).det<0 ∧ (G z.1 z.2).transpose=G z.1 z.2 ∧
      ∃ A : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,chartB (G z.1) z.2 a b=graphMinkowskiPair (A a) (A b))  → 
    (∀ z∈U,∀ h : ℝ,G z.1 (actualAxisRepack.symm (0,z.2))=G z.1 (actualAxisRepack.symm (h,z.2)))  → 
    0<graphActualClockSquare (G s) σ (actualAxisRepack.symm (0,x))  → 
    chartB (G s) (actualAxisRepack.symm (0,x)) T T<0  → 
    0<fderiv ℝ σ (actualAxisRepack.symm (0,x)) T  → 
    (∀ n≥N,∀ y∈V,u n y∈Icc lo hi)  → 
    (∀ n≥N,∀ y,(t n,y)∈U → 
      let p := actualGraphTiltedRepackImmersion (u n) y
      let n₀ := stationaryGraphNormalCoord (G (t n)) (actualGraphVerticalPhysicalSlope (u n)) p
      let f := -chartB (G (t n)) p n₀ (graphActualTemporalObserver (G (t n)) σ p)
      0<f∧f≤B)  → 
    Nonempty (C30RTod5SharpCoreComparisonOrbitRoom G t u s x V₀ N) := by
  intro σ T O gSmooth tensor stat q0 T0 d0 H A
  let j : (ℝ×SpaceModel) → ℝ×SpaceTimeModel := fun z=>(z.1,actualAxisRepack.symm (0,z.2))
  have jSmooth : ContDiff ℝ ∞ j :=
    contDiff_fst.prodMk (actualAxisRepack.symm.contDiff.comp (contDiff_const.prodMk contDiff_snd))
  have jO : MapsTo j U O := by
    intro z Z
    change (z.1,(actualAxisRepack (actualAxisRepack.symm (0,z.2))).2)∈U
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  let F (z : ℝ×SpaceModel) := G z.1 (j z).2
  have Fc (i j' : Ix4) : ContDiffOn ℝ ∞ (fun z=>F z i j') U :=
    (gSmooth i j').comp jSmooth.contDiffOn jO
  have Fd (z : ℝ×SpaceModel) (Z : z∈U) : (F z).det≠0 :=
    (tensor (j z) (jO Z)).1.ne
  let q : ℝ×SpaceModel → ℝ := fun z=>graphActualClockSquare (G z.1) σ (j z).2
  let W : ℝ×SpaceModel → ℝ := fun z=>chartB (G z.1) (j z).2 T T
  let d : ℝ×SpaceModel → ℝ := fun z=>fderiv ℝ σ (j z).2 T
  let σcov (i : Ix4) (z : ℝ×SpaceModel) := graphActualClockCovector σ (j z).2 i
  let V₁ : Set SpaceTimeModel := (fun z : SpaceTimeModel=>(actualAxisRepack z).2) ⁻¹' V
  have V₁o : IsOpen V₁ := Vopen.preimage (continuous_snd.comp actualAxisRepack.continuous)
  have clockSmooth : ContDiffOn ℝ ∞ σ V₁ := by
    change ContDiffOn ℝ ∞ (fun z : SpaceTimeModel=>axisRead 0 z-w (actualAxisRepack z).2+c) V₁
    exact ((axisRead 0).contDiff.contDiffOn.sub
      (wc.comp (contDiff_snd.comp actualAxisRepack.contDiff).contDiffOn (fun _ Z=>Z))).add contDiffOn_const
  have jV (z : ℝ×SpaceModel) (Z : z∈U) : (j z).2∈V₁ := by
    change (actualAxisRepack (actualAxisRepack.symm (0,z.2))).2∈V
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact @UV z Z
  have J1 : ContDiffOn ℝ 1 (Prod.snd∘j) U :=
    (contDiff_snd.comp jSmooth).contDiffOn.of_le (by simp)
  have DC (a : SpaceTimeModel) :
      ContinuousOn (fun z : ℝ×SpaceModel=>fderiv ℝ σ (j z).2 a) U :=
    (((clockSmooth.fderiv_of_isOpen V₁o (m:=1) (by simp)).clm_apply contDiffOn_const).comp
      J1 (fun z Z=>jV z Z)).continuousOn
  have S (i : Ix4) : ContinuousOn (σcov i) U := DC (eAxis i)
  have qi : ContinuousOn q U := by
    change ContinuousOn (fun z=> -(∑ i : Ix4,σcov i z*∑ j : Ix4,(F z)⁻¹ i j*σcov j z)) U
    exact (continuousOn_finset_sum _ (fun i _=>(S i).mul
      (continuousOn_finset_sum _ (fun j _=>
        (actualMatrix_inverse_coefficient_contDiffOn U F Fc Fd i j).continuousOn.mul (S j))))).neg
  have Wi : ContinuousOn W U := by
    change ContinuousOn (fun z=>chartB (G z.1) (j z).2 T T) U
    simp_rw [chartB_eval]
    apply continuousOn_finset_sum _
    intro i _
    apply continuousOn_finset_sum _
    intro j' _
    change ContinuousOn (fun z=>F z i j'*(T.ofLp i*T.ofLp j')) U
    exact (Fc i j').continuousOn.mul continuousOn_const
  have di : ContinuousOn d U := DC T
  let δ := Real.sqrt (-W (s,x)/2)
  have δp : 0<δ := Real.sqrt_pos.mpr (by change 0< -W (s,x)/2; linarith only [T0])
  have δsq : δ^2= -W (s,x)/2 := Real.sq_sqrt (by change 0≤ -W (s,x)/2; linarith only [T0])
  let D₀ := U∩q ⁻¹' Ioi (0:ℝ) ∩ W ⁻¹' Iio (-δ^2)∩d ⁻¹' Ioi (0:ℝ)
  have O₀ : IsOpen D₀ :=
    ((di.mono (show U∩q ⁻¹' Ioi (0:ℝ)∩W ⁻¹' Iio (-δ^2)⊆U from fun _ H=>H.1.1)).isOpen_inter_preimage
      ((Wi.mono (show U∩q ⁻¹' Ioi (0:ℝ)⊆U from inter_subset_left)).isOpen_inter_preimage
        (qi.isOpen_inter_preimage Uo isOpen_Ioi) isOpen_Iio) isOpen_Ioi)
  have inD : (s,x)∈D₀ := by
    refine ⟨⟨⟨SX,q0⟩,?_⟩,d0⟩
    change W (s,x)< -δ^2
    rw [δsq]
    exact (by change W (s,x)< -(-W (s,x)/2); linarith only [T0])
  obtain ⟨r,r0,cover⟩ := Metric.mem_nhds_iff.mp (O₀.mem_nhds inD)
  let J := ball s (r/2)
  let D := ball x (r/2)
  let C₀ := closedBall s (r/2)
  let C₁ := closedBall x (r/2)
  have closed (z : ℝ×SpaceModel) (Z : z∈C₀×ˢC₁) : z∈D₀ := by
    apply cover
    apply mem_ball.mpr
    have E := (mem_closedBall.mp Z.1).trans_lt (half_lt_self r0)
    have F := (mem_closedBall.mp Z.2).trans_lt (half_lt_self r0)
    simpa only [Prod.dist_eq,max_lt_iff] using And.intro E F
  have near (z : ℝ×SpaceModel) (Z : z∈J×ˢD) : z∈D₀ :=
    closed z ⟨ball_subset_closedBall Z.1,ball_subset_closedBall Z.2⟩
  have σstat (z : ℝ×SpaceModel) (Z : z∈U) (h : ℝ) :
      graphActualClockCovector σ (actualAxisRepack.symm (h,z.2))=(fun i=>σcov i z) ∧
      fderiv ℝ σ (actualAxisRepack.symm (h,z.2)) T=d z := by
    have WD : DifferentiableAt ℝ w z.2 :=
      (wc.contDiffAt (Vopen.mem_nhds (@UV z Z))).differentiableAt (by simp)
    have D₁ : DifferentiableAt ℝ w (actualAxisRepack (actualAxisRepack.symm (h,z.2))).2 := by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using WD
    have D₂ : DifferentiableAt ℝ w (actualAxisRepack (j z).2).2 := by
      simpa only [j,ContinuousLinearEquiv.apply_symm_apply] using WD
    constructor
    · change graphActualClockCovector (c30rTod5TrueComparisonClock w c) (actualAxisRepack.symm (h,z.2))=
        graphActualClockCovector (c30rTod5TrueComparisonClock w c) (j z).2
      rw [c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height w c _ D₁,
        c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height w c _ D₂]
      simp only [j,ContinuousLinearEquiv.apply_symm_apply,Prod.snd]
    · change fderiv ℝ (c30rTod5TrueComparisonClock w c) (actualAxisRepack.symm (h,z.2)) T=
        fderiv ℝ (c30rTod5TrueComparisonClock w c) (actualAxisRepack.symm (0,z.2)) T
      rw [c30rTod5_the_differential_of_the_same_fixed_comparison_clock_ignores_only_the_stationary_coordinate w c z.2 h WD,
        c30rTod5_the_differential_of_the_same_fixed_comparison_clock_ignores_only_the_stationary_coordinate w c z.2 0 WD]
  have qc (z : ℝ×SpaceModel) (Z : z∈U) (h : ℝ) :
      graphActualClockSquare (G z.1) σ (actualAxisRepack.symm (h,z.2))=q z := by
    change graphActualClockSquare (G z.1) σ (actualAxisRepack.symm (h,z.2))=
      graphActualClockSquare (G z.1) σ (j z).2
    simp only [graphActualClockSquare,graphActualClockGradient,(σstat z Z h).1,j,
      (stat z Z h).symm,σcov]
  let K := C₀×ˢ(actualAxisRepack.symm '' (Icc lo hi×ˢC₁))
  let O₁ := (fun z : ℝ×SpaceTimeModel=>(z.1,(actualAxisRepack z.2).2)) ⁻¹' D₀
  have O₁o : IsOpen O₁ := O₀.preimage (continuous_fst.prodMk
    (continuous_snd.comp (actualAxisRepack.continuous.comp continuous_snd)))
  have KO : K⊆O₁ := by
    rintro ⟨j,h⟩ ⟨I,⟨⟨t,y⟩,⟨T,C⟩,rfl⟩⟩
    change (j,(actualAxisRepack (actualAxisRepack.symm (t,y))).2)∈D₀
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact closed (j,y) ⟨I,C⟩
  have O₁O : O₁⊆O := fun z Z=>Z.1.1.1
  have osc : ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>σ z.2) O₁ := by
    refine clockSmooth.comp contDiff_snd.contDiffOn ?_
    intro z Z
    have ZU : (z.1,(actualAxisRepack z.2).2)∈U := O₁O Z
    exact @UV (z.1,(actualAxisRepack z.2).2) ZU
  have temp (z : ℝ×SpaceTimeModel) (Z : z∈O₁) : 0<graphActualClockSquare (G z.1) σ z.2 := by
    let y := (actualAxisRepack z.2).2
    let h := (actualAxisRepack z.2).1
    have E : actualAxisRepack.symm (h,y)=z.2 := actualAxisRepack.symm_apply_apply z.2
    rw [←E,qc _ (O₁O Z) h]
    exact Z.1.1.2
  obtain ⟨a,b,C,L,a0,b0,C0,L0,price⟩ :=
    c30rTod5_one_fixed_actual_temporal_clock_pays_all_original_ambient_jets_on_each_compact_sharp_room
      G σ O₁ K O₁o ((isCompact_closedBall _ _).prod
        ((isCompact_Icc.prod (isCompact_closedBall _ _)).image actualAxisRepack.symm.continuous))
      KO (fun i j=>(gSmooth i j).mono O₁O)
      (fun z Z=>isUnit_iff_ne_zero.mpr (tensor z (O₁O Z)).1.ne) osc temp
  refine ⟨{
    J := J, V := D, openJ := isOpen_ball, openV := isOpen_ball, sJ := mem_ball_self (half_pos r0),
    xV := mem_ball_self (half_pos r0), sub := ?_, σ := σ, v := v,
    a := a, b := b, c := C, L := L, M := B, δ := δ, a0 := a0, M0 := Bpos, δ0 := δp,
    jet := ?_, real := ?_, stat := ?_, time := ?_, weighted := ?_ }⟩
  · intro y Y
    exact Vbase (UV (near (s,y) ⟨mem_ball_self (half_pos r0),Y⟩).1.1.1)
  · intro i j
    apply (gSmooth i j).mono
    intro z Z
    exact (near (z.1,(actualAxisRepack z.2).2) Z).1.1.1
  · intro j J y Y h
    exact tensor (j,actualAxisRepack.symm (h,y)) (by
      change (j,(actualAxisRepack (actualAxisRepack.symm (h,y))).2)∈U
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact (near (j,y) ⟨J,Y⟩).1.1.1)
  · intro j J y Y h
    exact stat (j,y) (near (j,y) ⟨J,Y⟩).1.1.1 h
  · intro α AJ y Y h
    have Q := near (α,y) ⟨AJ,Y⟩
    let b := actualAxisRepack.symm (h,y)
    have eq : chartB (G α) b T T=W (α,y) := by
      simp only [chartB_eval,b,W,j,←stat (α,y) Q.1.1.1 h]
    exact ⟨eq.symm ▸ Q.1.2.le,(σstat (α,y) Q.1.1.1 h).2.symm ▸ Q.2⟩
  · intro n nN j y Y₀ z ν θ
    have U₀ : (t n,y)∈U := (near (t n,y) ⟨j,Y₀⟩).1.1.1
    have yV : y∈V := UV U₀
    have inV : z∈V₁ := by
      change (actualAxisRepack (actualGraphTiltedRepackImmersion (u n) y)).2∈V
      simpa only [actualGraphTiltedRepackImmersion,ContinuousLinearEquiv.apply_symm_apply] using yV
    have K₀ : (t n,z)∈K :=
      ⟨ball_subset_closedBall j,⟨(u n y,y),⟨H n nN y yV,ball_subset_closedBall Y₀⟩,rfl⟩⟩
    exact ⟨(clockSmooth.contDiffAt (V₁o.mem_nhds inV)).of_le (by simp),price _ K₀,(A n nN y U₀).1,(A n nN y U₀).2⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_one_real_fixed_comparison_clock_and_original_sharp_family_produce_the_local_bad_height_orbit_room
