import C30RTod5TheActualCofinalSourceGraphsProduceTheirFullOriginalNativeMaximalRoomR6
import C30RTod5TheSameMovingSharpJetPaysTheActualFinalHorizontalLapseR3
import C30RSeatHorizontalShapeGlobal

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.StationaryTransform
open Tod3.SpinClifford
open scoped Manifold Topology ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

private theorem c30rTod5_real_native_R11_height_jet_pressure_has_its_true_stationary_graph_expression
    (G : Cov2) (u : SpaceModel→ℝ) (x : SpaceModel) :
    actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay u x)=
      stationaryGraphPressure G (c30rHeightSlope u) (c30rHeightPoint u x) := by
  unfold actualGraphNativeFullJetPressure stationaryGraphPressure c30rHeightSlope
  simp only [actualGraphFullJetDisplay,actualGraphNativeFullJetEvent,c30rHeightPoint,
    ContinuousLinearEquiv.apply_symm_apply,horizonWrittenDualVector,WithLp.ofLp_toLp,
    endUnitAxis_basis]

private theorem c30rTod5_native_full_height_event_is_its_original_stationary_event
    (u : SpaceModel→ℝ) (x : SpaceModel) :
    actualGraphNativeFullJetEvent (actualGraphFullJetDisplay u x)=c30rHeightPoint u x := by
  simp only [actualGraphNativeFullJetEvent,actualGraphFullJetDisplay,c30rHeightPoint]

private theorem c30rTod5_original_stationary_contact_pays_the_very_same_full_jet_gap
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (u : C30RBase H→ℝ)
    (pre : let A := c30rPhysicalReadout D Q s u p
      s∈Icc (0:ℝ) 1 ∧ 0<A.2.1 ∧ 0<A.2.2 ∧
      c30rScaledPhysicalLapse s A.2.1 A.2.2≤c30rLocalMassRead s A.2.1) :
    let x := c30rModelCenter H p
    let J := actualGraphFullJetDisplay (c30rNativeHeight H u p) x
    let G := c30rGSharpFromOriginal D Q p s
    s∈Icc (0:ℝ) 1 ∧ 0<actualGraphNativeFullJetPressure G J ∧
      0≤(1+s)^4/4-(1-s^2)*
        (c30rSourceL D Q p s (actualGraphNativeFullJetEvent J))^((2:ℝ)/3)/
        actualGraphNativeFullJetPressure G J := by
  let x := c30rModelCenter H p
  let f := c30rNativeHeight H u p
  let J := actualGraphFullJetDisplay f x
  let G := c30rGSharpFromOriginal D Q p s
  let A := c30rPhysicalReadout D Q s u p
  let z := c30rHeightPoint f x
  let Lj := c30rSourceL D Q p s (actualGraphNativeFullJetEvent J)
  let Pj := actualGraphNativeFullJetPressure G J
  have e : actualGraphNativeFullJetEvent J=z :=
    c30rTod5_native_full_height_event_is_its_original_stationary_event f x
  have readL : c30rSourceL D Q p s z=A.2.1 := rfl
  have readP : stationaryGraphPressure G (c30rHeightSlope f) z=A.2.2 := rfl
  have Lh : Lj=A.2.1 :=
    (congrArg (c30rSourceL D Q p s) e).trans readL
  have Ph : Pj=A.2.2 :=
    (c30rTod5_real_native_R11_height_jet_pressure_has_its_true_stationary_graph_expression G f x).trans readP
  change s∈Icc (0:ℝ) 1 ∧ 0<A.2.1 ∧ 0<A.2.2 ∧
      c30rScaledPhysicalLapse s A.2.1 A.2.2≤c30rLocalMassRead s A.2.1 at pre
  obtain ⟨I, Lp, Pp, cap⟩ := pre
  have bound := (c30rContactIffRealConePrice s A.2.1 A.2.2 I.1 I.2 Lp Pp).mp cap
  have pw : (A.2.1^(1/3:ℝ))^2=A.2.1^(2/3:ℝ) := by
    rw [pow_two,←Real.rpow_add Lp]
    norm_num
  -- Rewrite the scalar argument only. In particular, the real event
  -- remains opaque when forming the inequality's proof term.
  have h : (1-s^2)*A.2.1^(2/3:ℝ)/A.2.2≤(1+s)^4/4 := by
    rw [pw] at bound
    apply (div_le_iff₀ Pp).mpr
    linarith only [bound]
  let gap (L P : ℝ) := (1+s)^4/4-(1-s^2)*L^((2:ℝ)/3)/P
  have gapA : 0≤gap A.2.1 A.2.2 := sub_nonneg.mpr h
  have gapJ : gap Lj Pj=gap A.2.1 A.2.2 := congrArg₂ gap Lh Ph
  change s∈Icc (0:ℝ) 1 ∧ 0<Pj ∧ 0≤gap Lj Pj
  exact ⟨I,lt_of_lt_of_eq Pp Ph.symm,gapA.trans_eq gapJ.symm⟩

/-- A local construction only needs to run after the actual original
height at its centre converges. Any cofinal sequence has a further
subsequence with this property, and the returned physical germs still
read the original cofinal sequence and the very same graph jets. -/
private theorem c30rTod5_rooms_at_an_actual_converging_center_supply_every_cofinal_original_subsequence
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (u : ℕ→C30RBase H→ℝ)
    (bounded : ∀ p,∃ a b : ℝ,∀ᶠ n in atTop,u n p∈Icc a b)
    (nativeRooms : ∀ (d : ℕ→ℕ),StrictMono d→∀ (p : C30RBase H) (a : ℝ),
      Tendsto (fun n=>u (d n) p) atTop (𝓝 a)→
      Nonempty (C30RTod5CofinalOriginalFirstJetRoom D Q 0 u d p)) :
    ∀ (d : ℕ→ℕ),StrictMono d→∀ p,
      Nonempty (C30RTod5CofinalOriginalFirstJetRoom D Q 0 u d p) := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  intro d dm p
  obtain ⟨lo,hi,bdd⟩ := bounded p
  obtain ⟨N,late⟩ := eventually_atTop.mp (dm.tendsto_atTop.eventually bdd)
  let height : ℕ→ℝ := fun n=>u (d (N+n)) p
  obtain ⟨a,_,j,jm,jlim⟩ :=
    (isCompact_Icc (a:=lo) (b:=hi)).tendsto_subseq (x:=height)
      (fun n=>late _ (Nat.le_add_right _ _))
  let e : ℕ→ℕ := fun n=>N+j n
  have em : StrictMono e := fun m n mn=>Nat.add_lt_add_left (jm mn) N
  have centre : Tendsto (fun n=>u ((d∘e) n) p) atTop (𝓝 a) := jlim
  obtain ⟨R⟩ := nativeRooms (d∘e) (dm.comp em) p a centre
  let back : C30RTod5CofinalReturnedNativeRoom D Q 0 u d p :=
    { V := R.native.V
      openV := R.native.openV
      point := R.native.point
      inside := R.native.inside
      w := R.native.w
      smooth := R.native.smooth
      equation := R.native.equation
      read := by
        intro y Y
        obtain ⟨k,q,kL,qL,vL⟩ := R.native.read y Y
        exact ⟨e∘k,q,em.tendsto_atTop.comp kL,qL,vL⟩ }
  exact ⟨⟨back,e∘R.select,em.comp R.selectMono,R.centerJet⟩⟩

attribute [local irreducible] chartB c30rGSharpFromOriginal c30rNativeHeight c30rHeightPoint
  actualGraphNativeFullJetEvent actualGraphFullJetDisplay actualGraphNativeFullJetPressure
  c30rSourceL c30rPhysicalReadout

set_option diagnostics true in
set_option maxHeartbeats 1200000 in
/-- The first jets of the same physical finite graphs suffice for
the continuum contact inequality at s=0. The original local R11
maximal equation supplies the limiting equation, instead of
requiring convergence of second derivatives of all approximants.
The actual height diagonal, both the intrinsic shape trace and
the measured 0<N≤m refer to that single physical section. -/
theorem c30rTod5_the_same_cofinal_original_heights_give_one_horizontal_maximal_section_with_its_own_contact_cap
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p₀ : C30RBase H) (u : ℕ→C30RBase H→ℝ) (s : ℕ→ℝ) (sL : Tendsto s atTop (𝓝 0))
    (h0 : ∀ᶠ n in atTop,u n p₀=0)
    (bounded : ∀ p,∃ a b : ℝ,∀ᶠ n in atTop,u n p∈Icc a b)
    (close : ∀ (p : C30RBase H) (ε : ℝ),0<ε→
      ∃ N : ℕ,∀ᶠ q in 𝓝 p,∀ n≥N,dist (u n q) (u n p)<ε)
    (raw : ∀ p,c30rOldKillingNormAtBase D p<1)
    (pre : ∀ p,∀ᶠ i in atTop,
      let A := c30rPhysicalReadout D Q (s i) (u i) p
      s i∈Icc (0:ℝ) 1 ∧ 0<A.2.1 ∧ 0<A.2.2 ∧
        c30rScaledPhysicalLapse (s i) A.2.1 A.2.2≤c30rLocalMassRead (s i) A.2.1)
    (nativeRooms : ∀ (d : ℕ→ℕ),StrictMono d→∀ (p : C30RBase H) (a : ℝ),
      Tendsto (fun n=>u (d n) p) atTop (𝓝 a)→
      Nonempty (C30RTod5CofinalOriginalFirstJetRoom D Q 0 u d p)) :
    letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
    ∃ (d : ℕ→ℕ) (w : C30RBase H→ℝ) (σ : C30RBase H→H.actualOutsideOpen),
      StrictMono d ∧ ContMDiff CutModel RModel ∞ w ∧ w p₀=0 ∧
      ContMDiff CutModel STModel ∞ σ ∧
      ∀ p,σ p=D.product (w p,p) ∧ H.actualOrbitProjection (σ p)=p ∧
        c30rZeroPhysicalGraphLaw D Q p (c30rNativeHeight H w p) ∧
        c30rZeroMeasuredSectionAt D Q p (c30rNativeHeight H w p) ∧
        c30rZeroIntrinsicGeometryAt D Q p (c30rNativeHeight H w p) ∧
        Tendsto (fun n=>u (d n) p) atTop (𝓝 (w p)) := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
  have rooms (k : ℕ→ℕ) (km : StrictMono k) (q : C30RBase H) :
      Nonempty (C30RTod5CofinalOriginalFirstJetRoom D Q 0 u k q) :=
    c30rTod5_rooms_at_an_actual_converging_center_supply_every_cofinal_original_subsequence
      D Q u bounded nativeRooms k km q
  have Grooms (k : ℕ→ℕ) (km : StrictMono k) (q : C30RBase H) :
      Nonempty (C30RTod5CofinalReturnedNativeRoom D Q 0 u k q) :=
    (rooms k km q).map (fun (R : C30RTod5CofinalOriginalFirstJetRoom D Q 0 u k q)=>R.native)
  obtain ⟨d,w,σ,dm,ws,w0,σs,read,moving⟩ :=
    c30rTod5_one_cofinal_original_height_retains_every_returned_physical_maximal_germ
      D Q 0 p₀ u h0 bounded close Grooms
  refine ⟨d,w,σ,dm,ws,w0,σs,?_⟩
  intro p
  obtain ⟨W⟩ := rooms d dm p
  let e := extChartAt CutModel p
  let x := c30rModelCenter H p
  let v : SpaceModel→ℝ := W.native.w
  have vread : v=W.native.w := rfl
  clear_value v
  let j := d∘W.select
  have jm : Tendsto j atTop atTop := dm.tendsto_atTop.comp W.selectMono.tendsto_atTop
  have RV (y : SpaceModel) (Y : y∈W.native.V) :
      c30rNativeHeight H w p y=v y := by
    obtain ⟨k,a,kL,aL,al⟩ := W.native.read y Y
    have hLim : Tendsto (fun n=>u (d (k n)) (a n)) atTop (𝓝 (w (e.symm y))) :=
      moving (e.symm y) k a kL aL
    have eq : w (e.symm y)=v y := by
      rw [vread]
      exact tendsto_nhds_unique hLim al
    simpa only [c30rNativeHeight,Function.comp_apply,e] using eq
  have germ : c30rNativeHeight H w p=ᶠ[𝓝 x] v :=
    (W.native.openV.eventually_mem W.native.point).mono RV
  let jet (n : ℕ) := actualGraphFullJetDisplay (c30rNativeHeight H (u (j n)) p) x
  let E := actualGraphFullJetDisplay v x
  let z := c30rHeightPoint v x
  have jetL : Tendsto jet atTop (𝓝 E) := by
    change Tendsto (fun n=>actualGraphFullJetDisplay (c30rNativeHeight H (u (d (W.select n))) p) x)
      atTop (𝓝 (actualGraphFullJetDisplay v x))
    rw [vread]
    exact W.centerJet
  have hevr : actualGraphNativeFullJetEvent E=z :=
    c30rTod5_native_full_height_event_is_its_original_stationary_event v x
  obtain ⟨inside,old⟩ := c30rGenuineHeightReadsOldNorm D p v
  have rawz : c30rOriginalF H (c30rSourceRoom D p z)<1 := old.trans_lt (raw p)
  have zeroAtZ : (0,z)∈c30rTod5ActualOpenRawSharpRoom D Q p :=
    c30rTod5_the_closed_actual_parameter_interval_lives_inside_one_genuinely_open_original_metric_room_where_expected
      D Q p z inside 0 ⟨le_rfl,zero_le_one⟩ (Or.inr rawz)
  have zeroRoom : (0,actualGraphNativeFullJetEvent E)∈c30rTod5ActualOpenRawSharpRoom D Q p :=
    (congrArg (fun t : SpaceTimeModel=>(0,t)∈c30rTod5ActualOpenRawSharpRoom D Q p) hevr).mpr zeroAtZ
  have contact : ∀ᶠ n in atTop,
      let G := fun a=>c30rGSharpFromOriginal D Q p a
      (s∘j) n∈Icc (0:ℝ) 1 ∧
      0<actualGraphNativeFullJetPressure (G ((s∘j) n)) (jet n) ∧
      0≤(1+(s∘j) n)^4/4-(1-((s∘j) n)^2)*
        (c30rSourceL D Q p ((s∘j) n) (actualGraphNativeFullJetEvent (jet n)))^((2:ℝ)/3)/
        actualGraphNativeFullJetPressure (G ((s∘j) n)) (jet n) := by
    exact (jm.eventually (pre p)).mono (fun n Hn=>
      c30rTod5_original_stationary_contact_pays_the_very_same_full_jet_gap
        D Q p (s (j n)) (u (j n)) Hn)
  let G := c30rGSharpFromOriginal D Q p 0
  let L := c30rSourceL D Q p 0 z
  let P := stationaryGraphPressure G (c30rHeightSlope v) z
  obtain ⟨Pp₀,Np₀,Nm₀,_⟩ :=
    c30rTod5_the_actual_R11_moving_contact_gaps_pay_the_same_zero_parameter_graphs_physical_lapse_and_mass
      D Q p (s∘j) jet E (sL.comp jm) jetL zeroRoom contact
  let P₀ := actualGraphNativeFullJetPressure G E
  let L₀ := c30rSourceL D Q p 0 (actualGraphNativeFullJetEvent E)
  have pEq : P₀=P :=
    c30rTod5_real_native_R11_height_jet_pressure_has_its_true_stationary_graph_expression G v x
  have lEq : L₀=L := congrArg (c30rSourceL D Q p 0) hevr
  have nEq : c30rScaledPhysicalLapse 0 L₀ P₀=c30rScaledPhysicalLapse 0 L P :=
    congrArg₂ (c30rScaledPhysicalLapse 0) lEq pEq
  have mEq : c30rLocalMassRead 0 L₀=c30rLocalMassRead 0 L :=
    congrArg (c30rLocalMassRead 0) lEq
  have Pp : 0<P := lt_of_lt_of_eq Pp₀ pEq
  have Np : 0<c30rScaledPhysicalLapse 0 L P := lt_of_lt_of_eq Np₀ nEq
  have Nm : c30rScaledPhysicalLapse 0 L P≤c30rLocalMassRead 0 L :=
    (le_of_eq nEq.symm).trans (Nm₀.trans_eq mEq)
  have Lp₀ : 0<L₀ :=
    (c30rTod5_the_same_original_sharp_open_room_carries_its_jointly_smooth_true_positive_L D Q p).2 _ zeroRoom
  have Lp : 0<L := lt_of_lt_of_eq Lp₀ lEq
  have cap : 4*(L^(1/3:ℝ))^2≤P := by
    simpa only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero,zero_add,add_zero,one_pow,one_mul,mul_one] using
      (c30rContactIffRealConePrice 0 L P (le_refl _) zero_le_one Lp Pp).mp Nm
  let N := L^(-(2/3):ℝ)*
    (-chartB G z (stationaryGraphNormalCoord G (c30rHeightSlope v) z) (eAxis 0))
  have measure : c30rScaledPhysicalLapse 0 L P=N := by
    simpa only [N,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero,Real.sqrt_one,one_mul] using
      c30rScaledPhysicalLapse_is_pairing G (c30rHeightSlope v) z
        (c30rPhysicalSharp_symmetric D Q p 0 z) (c30rPressure_forces_metric_nonsingular G _ z Pp) 0 L Lp
  have law0 : c30rZeroPhysicalGraphLaw D Q p v := by
    have nativeEq : c30rTod5CofinalNativeMaximalAt D Q 0 p v := by
      rw [vread]
      exact W.native.equation
    exact ⟨nativeEq.1,Lp,cap,Pp,lt_of_lt_of_eq Np measure,(le_of_eq measure.symm).trans Nm⟩
  have law : c30rZeroPhysicalGraphLaw D Q p (c30rNativeHeight H w p) :=
    c30rZeroPhysicalGraphLaw_germ D Q p _ _ germ law0
  have ws2 : ContDiffAt ℝ 2 (c30rNativeHeight H w p) x :=
    (c30rSmoothOrbitHeightInItsOwnChart H w ws p).of_le (by simp)
  have wd : DifferentiableAt ℝ (c30rNativeHeight H w p) x := ws2.differentiableAt (by norm_num)
  exact ⟨(read p).1,(read p).2.1,law,c30rZeroEquationGivesOriginalMeasuredSection D Q p _ wd (raw p) law,
    c30rTrueZeroGraphPaysHorizontalGeometry D Q p _ ws2 (raw p) law,(read p).2.2.1⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_cofinal_original_heights_give_one_horizontal_maximal_section_with_its_own_contact_cap
