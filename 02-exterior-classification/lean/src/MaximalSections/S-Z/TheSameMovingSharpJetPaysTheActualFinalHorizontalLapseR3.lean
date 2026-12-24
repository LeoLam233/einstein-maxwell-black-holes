import C30RTod5ActualOriginalSharpOpenRoomHasEveryWrittenLorentzColumn
import C30RTod5OldNativePressureChamberR3
import C30RSeatHorizontalContactPressure

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- The two scalar expressions on the finite coordinate datum
are proved smooth before the physical chart is substituted. This
keeps the manifold/chart abbreviations out of any scalar tactics. -/
private theorem c30rTod5_native_ratio_smooth_on_the_finite_original_data
    (z : ℝ×C30ROldData) (hs : 1+z.1≠0) (hq : c30rDataDen z≠0) :
    ContDiffAt ℝ ∞ c30rDataL z := by
  have s : ContDiffAt ℝ ∞ (Prod.fst : ℝ×C30ROldData→ℝ) z := contDiffAt_fst
  have o : ContDiffAt ℝ ∞ (Prod.snd : ℝ×C30ROldData→C30ROldData) z := contDiffAt_snd
  have g : ContDiffAt ℝ ∞ (fun y : ℝ×C30ROldData=>y.2.1 0 0) z :=
    contDiffAt_pi.mp (contDiffAt_pi.mp o.fst 0) 0
  have a : ContDiffAt ℝ ∞ (fun y : ℝ×C30ROldData=>y.2.2.1) z := o.snd.fst
  have b : ContDiffAt ℝ ∞ (fun y : ℝ×C30ROldData=>y.2.2.2.1) z := o.snd.snd.fst
  have ψ : ContDiffAt ℝ ∞ (fun y : ℝ×C30ROldData=>y.2.2.2.2) z := o.snd.snd.snd
  have one : ContDiffAt ℝ ∞ (fun _ : ℝ×C30ROldData=>(1:ℝ)) z := contDiffAt_const
  have two : ContDiffAt ℝ ∞ (fun _ : ℝ×C30ROldData=>(2:ℝ)) z := contDiffAt_const
  have shift : ContDiffAt ℝ ∞ (fun y : ℝ×C30ROldData=>c30rSourceLambda y.1) z := by
    change ContDiffAt ℝ ∞ (fun y : ℝ×C30ROldData=>(1-y.1)/(1+y.1)) z
    exact (one.sub s).div (one.add s) hs
  have W : ContDiffAt ℝ ∞ (fun y : ℝ×C30ROldData=>
      (1+y.2.1 0 0+y.2.2.1^2+y.2.2.2.1^2)/2) z :=
    (((one.add g).add (a.pow 2)).add (b.pow 2)).div two (by norm_num)
  have B : ContDiffAt ℝ ∞ c30rDataRealD z := by
    change ContDiffAt ℝ ∞ (fun y : ℝ×C30ROldData=>
      (y.1+(1-y.1)*((1+y.2.1 0 0+y.2.2.1^2+y.2.2.2.1^2)/2))^2+
        ((1-y.1)*y.2.2.2.2/2)^2) z
    exact ((s.add ((one.sub s).mul W)).pow 2).add ((((one.sub s).mul ψ).div two (by norm_num)).pow 2)
  have C : ContDiffAt ℝ ∞ c30rDataDen z := one.add (shift.mul g)
  change ContDiffAt ℝ ∞ (c30rDataRealD/c30rDataDen) z
  exact B.div C hq

private theorem c30rTod5_the_real_source_L_is_its_finite_normalization_read
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (z : SpaceTimeModel) (Z : c30rInsideSource H p z) :
    c30rSourceL D Q p s z=c30rDataL (s,c30rOldData D Q p z) := by
  let f := c30rSourceRoom D p z
  have time := c30rSourceClockIsOriginal D p z Z
  have g00 : c30rSourceMetric D p z 0 0=H.g f (H.T f) (H.T f) := by
    change H.g f (mfderiv STModel STModel (c30rSourceRoom D p) z (eAxis 0))
      (mfderiv STModel STModel (c30rSourceRoom D p) z (eAxis 0))=_
    rw [time]
  have realD : c30rDataRealD (s,c30rOldData D Q p z)=actualPhysicalD H Q.a Q.b Q.ψ s f :=
    c30rDataRealDEqualsOriginal D Q p s z Z
  have d : c30rDataDen (s,c30rOldData D Q p z)=1-c30rSourceLambda s*(-H.g f (H.T f) (H.T f)) := by
    change 1+c30rSourceLambda s*c30rSourceMetric D p z 0 0=_
    rw [g00]
    ring
  change actualPhysicalD H Q.a Q.b Q.ψ s f/(1-c30rSourceLambda s*(-H.g f (H.T f) (H.T f)))=
    c30rDataRealD (s,c30rOldData D Q p z)/c30rDataDen (s,c30rOldData D Q p z)
  rw [d,realD]

private theorem c30rTod5_real_contact_gap_pays_the_same_scalar_cone_price
    (s l p : ℝ) (I : s∈Icc (0:ℝ) 1) (lp : 0<l) (pp : 0<p)
    (gap : 0≤(1+s)^4/4-(1-s^2)*l^((2:ℝ)/3)/p) :
    c30rScaledPhysicalLapse s l p≤c30rLocalMassRead s l := by
  have sq : (l^(1/3:ℝ))^2=l^(2/3:ℝ) := by
    rw [pow_two,←Real.rpow_add lp]
    norm_num
  have b : (1-s^2)*l^(2/3:ℝ)/p≤(1+s)^4/4 := sub_nonneg.mp gap
  have c : (1-s^2)*l^(2/3:ℝ)≤((1+s)^4/4)*p := (div_le_iff₀ pp).mp b
  apply (c30rContactIffRealConePrice s l p I.1 I.2 lp pp).mpr
  rw [sq]
  linarith only [c]

/-- The ratio read by the same native graph and the continuation
contact formula is positive and jointly smooth on the honest open
raw physical room. No independent limiting conformal factor
is required in the δ→0 passage. -/
theorem c30rTod5_the_same_original_sharp_open_room_carries_its_jointly_smooth_true_positive_L
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) :
    let U := c30rTod5ActualOpenRawSharpRoom D Q p
    let L := fun z : ℝ×SpaceTimeModel=>c30rSourceL D Q p z.1 z.2
    ContDiffOn ℝ ∞ L U ∧ ∀ z∈U,0<L z := by
  intro U L
  let e : ℝ×SpaceTimeModel→ℝ×C30ROldData := fun z=>(z.1,c30rOldData D Q p z.2)
  refine ⟨?_,?_⟩
  · intro z Z
    have data : ContDiffAt ℝ ∞ (c30rOldData D Q p) z.2 :=
      c30rGenuineOriginalSourceDataSmooth D Q p z.2 Z.1
    have eS : ContDiffAt ℝ ∞ e z := contDiffAt_fst.prodMk (data.comp z contDiffAt_snd)
    have param : 1+(e z).1≠0 := Z.2.1
    have denp : 0<c30rDataDen (e z) := Z.2.2.1
    have sm : ContDiffAt ℝ ∞ c30rDataL (e z) :=
      c30rTod5_native_ratio_smooth_on_the_finite_original_data (e z) param denp.ne'
    have near : ∀ᶠ y : ℝ×SpaceTimeModel in 𝓝 z,c30rInsideSource H p y.2 :=
      continuous_snd.continuousAt.tendsto.eventually
        ((c30rInsideSourceOpen H p).mem_nhds Z.1)
    have eq : L=ᶠ[𝓝 z] c30rDataL∘e := by
      filter_upwards [near] with y Y
      exact c30rTod5_the_real_source_L_is_its_finite_normalization_read D Q p y.1 y.2 Y
    exact ((sm.comp z eS).congr_of_eventuallyEq eq).contDiffWithinAt
  · intro z Z
    change 0<c30rSourceL D Q p z.1 z.2
    rw [c30rTod5_the_real_source_L_is_its_finite_normalization_read D Q p z.1 z.2 Z.1]
    exact div_pos Z.2.2.2 Z.2.2.1

set_option maxHeartbeats 0 in
/-- Passage to s=0 for the real R11 joint jet, with its actual
moving event, pressure, and exact original conformal ratio.
The positive-parametric contact inequality alone pays the positive
limiting pressure and the physical 0<N≤m of the same limiting
graph, without taking the lapse of the untransformed s=1 section. -/
theorem c30rTod5_the_actual_R11_moving_contact_gaps_pay_the_same_zero_parameter_graphs_physical_lapse_and_mass
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℕ→ℝ) (w : ℕ→ActualGraphFullJet) (w₀ : ActualGraphFullJet)
    (sL : Tendsto s atTop (𝓝 0)) (wL : Tendsto w atTop (𝓝 w₀))
    (U0 : (0,actualGraphNativeFullJetEvent w₀)∈c30rTod5ActualOpenRawSharpRoom D Q p)
    (pre :
      let G := fun a=>c30rGSharpFromOriginal D Q p a
      ∀ᶠ n in atTop,
        s n∈Icc (0:ℝ) 1 ∧
        0<actualGraphNativeFullJetPressure (G (s n)) (w n) ∧
        0≤(1+s n)^4/4-(1-s n^2)*
          (c30rSourceL D Q p (s n) (actualGraphNativeFullJetEvent (w n)))^((2:ℝ)/3)/
          actualGraphNativeFullJetPressure (G (s n)) (w n)) :
    let p₀ := actualGraphNativeFullJetPressure (c30rGSharpFromOriginal D Q p 0) w₀
    let r₀ := c30rSourceL D Q p 0 (actualGraphNativeFullJetEvent w₀)
    let N := c30rScaledPhysicalLapse 0 r₀ p₀
    let m := c30rLocalMassRead 0 r₀
    0<p₀ ∧ 0<N ∧ N≤m ∧
      Tendsto (fun n=>c30rScaledPhysicalLapse (s n)
        (c30rSourceL D Q p (s n) (actualGraphNativeFullJetEvent (w n)))
        (actualGraphNativeFullJetPressure (c30rGSharpFromOriginal D Q p (s n)) (w n))) atTop (𝓝 N) := by
  intro p₀ r₀ N m
  let U : Set (ℝ×SpaceTimeModel) := c30rTod5ActualOpenRawSharpRoom D Q p
  let G : ℝ→Cov2 := fun s=>c30rGSharpFromOriginal D Q p s
  let E : (ℝ×ActualGraphFullJet)→(ℝ×SpaceTimeModel) := actualGraphJointPressureEvent
  let L : (ℝ×SpaceTimeModel)→ℝ := fun z=>c30rSourceL D Q p z.1 z.2
  let P : (ℝ×ActualGraphFullJet)→ℝ := actualGraphJointParameterPressure G
  let W : ℕ→ℝ×ActualGraphFullJet := fun n=>(s n,w n)
  let q₀ : ℝ×ActualGraphFullJet := (0,w₀)
  let ln : ℕ→ℝ := L∘E∘W
  let pn : ℕ→ℝ := P∘W
  have eu : E q₀∈U := U0
  have Econt : Continuous E :=
    continuous_fst.prodMk
      (actualGraph_native_cut_jet_reads_the_true_smooth_original_event.continuous.comp continuous_snd)
  have wlim : Tendsto W atTop (𝓝 q₀) := sL.prodMk_nhds wL
  have el : Tendsto (E∘W) atTop (𝓝 (E q₀)) := Econt.continuousAt.tendsto.comp wlim
  obtain ⟨Uo,gS,lor⟩ :=
    c30rTod5_the_original_open_sharp_parameter_room_is_one_full_native_Lorentz_chart_family D Q p
  have det (z : ℝ×SpaceTimeModel) (Z : z∈U) : (G z.1 z.2).det<0 := (lor z Z).1
  obtain ⟨LS,positiveL⟩ :=
    c30rTod5_the_same_original_sharp_open_room_carries_its_jointly_smooth_true_positive_L D Q p
  have localL : ContinuousAt L (E q₀) :=
    (LS.contDiffAt (Uo.mem_nhds eu)).continuousAt
  have localP : ContinuousAt P q₀ := by
    have cp : ContinuousOn P (E ⁻¹' U) :=
      c30rLead14_real_joint_graph_pressure_is_continuous_on_its_unchanged_chart G U gS det
    exact cp.continuousAt ((Uo.preimage Econt).mem_nhds eu)
  have ll : Tendsto ln atTop (𝓝 r₀) := localL.tendsto.comp el
  have pl : Tendsto pn atTop (𝓝 p₀) := localP.tendsto.comp wlim
  have lp₀ : 0<r₀ := positiveL (E q₀) eu
  have inroom : ∀ᶠ n in atTop,E (W n)∈U := el.eventually (Uo.eventually_mem eu)
  have raw : ∀ᶠ n in atTop,s n∈Icc (0:ℝ) 1 ∧ 0<pn n ∧
      0≤(1+s n)^4/4-(1-s n^2)*(ln n)^((2:ℝ)/3)/(pn n) := pre
  have admissible : ∀ᶠ n in atTop,
      0≤s n ∧ s n≤1 ∧ 0<ln n ∧ 0<pn n ∧
        c30rScaledPhysicalLapse (s n) (ln n) (pn n)≤c30rLocalMassRead (s n) (ln n) := by
    filter_upwards [raw,inroom] with n B V
    obtain ⟨I,pp,gap⟩ := B
    have lp : 0<ln n := positiveL (E (W n)) V
    exact ⟨I.1,I.2,lp,pp,
      c30rTod5_real_contact_gap_pays_the_same_scalar_cone_price (s n) (ln n) (pn n) I lp pp gap⟩
  obtain ⟨_,pp,Np,Nm,Dn⟩ := c30rClosedContactPaysLimitingCone s ln pn r₀ p₀ sL ll pl lp₀ admissible
  exact ⟨pp,Np,Nm,Dn⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_original_sharp_open_room_carries_its_jointly_smooth_true_positive_L
#print axioms EMClassification.Tod4.c30rTod5_the_actual_R11_moving_contact_gaps_pay_the_same_zero_parameter_graphs_physical_lapse_and_mass
