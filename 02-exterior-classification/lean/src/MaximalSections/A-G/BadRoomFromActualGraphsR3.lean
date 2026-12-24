import C30RLead14WrittenConnectionR2
import C30RLead14CommonMovingBuffer
import C30RLead14AffinePreservesTrueGraphR3
import C30RLead14MaximalActualWeakR3
import C30RLead14CompactControl

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric MeasureTheory TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

theorem c30rLead14_filling_pair_reads_the_same_symmetric_written_matrix
    (G : Cov2) (x a b : SpaceTimeModel) (S : ∀ i j,G x i j=G x j i) :
    actualFillingPair4 (G x) a b=chartB G x a b := by
  rw [c30rLead14_written_symm_of_same_matrix G x a b S,chartB_eval]
  unfold actualFillingPair4
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem c30rLead14_written_metric_has_no_kernel
    (G : Cov2) (x v : SpaceTimeModel) (D : (G x).det≠0)
    (P : ∀ a,chartB G x a v=0) : v=0 := by
  have Z : (G x) *ᵥ (fun j=>v j)=0 := by
    funext i
    have A := P (eAxis i)
    rw [chartB_eval] at A
    have er (j : Ix4) : eAxis i j=if j=i then 1 else 0 := rfl
    simp only [er,ite_mul,one_mul,zero_mul,mul_ite] at A
    rw [Finset.sum_eq_single i] at A
    · change (∑ j,G x i j*v j)=0
      simpa using A
    · intro j _ ji
      simp [ji]
    · simp
  have I : ((G x)⁻¹) *ᵥ ((G x) *ᵥ (fun j=>v j))=(fun j=>v j) := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr D),Matrix.one_mulVec]
  rw [Z,Matrix.mulVec_zero] at I
  ext j
  exact congrFun I.symm j

-- The proven matrix and graph operators enter through their exact interfaces.
attribute [local irreducible] chartB actualGraphNativeFullJetPressure
  stationaryGraphNormalCoord actualGraphImmersionMaximalGauge

set_option maxHeartbeats 0 in
/-- A cluster of genuine smooth maximal regraphs pays for the full
physical limit room. The connection, geodesic cone, compact convex
chamber, jet price and weak law are outputs, not further instances of
analytic hypotheses. The pointwise identifications still name the same
original event and its actual signed lapse. -/
theorem c30rLead14_classical_maximal_regraphs_pay_their_own_physical_bad_room
    {Y : Type*} [PseudoMetricSpace Y]
    (u L : ℕ→Y→ℝ) (i : ℕ→ℕ) (q : ℕ→Y) (x : Y) (h : ℝ)
    (v : SpaceModel) (base : SpaceModel→Y) (baseC : Continuous base) (base0 : base 0=x)
    (G : ℝ→Cov2) (U : Set (ℝ×SpaceTimeModel)) (Uo : IsOpen U)
    (gS : ∀ a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 a b) U)
    (gD : ∀ z∈U,(G z.1 z.2).det<0)
    (S : ∀ t z,(G t z).transpose=G t z)
    (F : ∀ z∈U,∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,chartB (G z.1) z.2 a b=graphMinkowskiPair (J a) (J b))
    (T : ∀ z∈U,chartB (G z.1) z.2 (eAxis 0) (eAxis 0)<0)
    (t : ℕ→ℝ) (s : ℝ) (tL : Tendsto t atTop (𝓝 s))
    (at0 : (s,actualAxisRepack.symm (0,0))∈U)
    (stat : ∃ A : SpaceModel→Matrix Ix4 Ix4 ℝ,
      ∀ y∈(fun z=>(s,z)) ⁻¹' U,G s y=A (actualGraphAffineTiltedOldSpatialRead v (actualAxisRepack y)))
    (w : ℕ→SpaceModel→ℝ) (ell : NNReal) (ρ m : ℝ) (ρ0 : 0<ρ) (m0 : 0<m)
    (a : ℕ→SpaceModel) (b : ℕ→ℝ)
    (aL : Tendsto a atTop (𝓝 0)) (bL : Tendsto b atTop (𝓝 0))
    (data : ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (w n) (ball (0 : SpaceModel) ρ) ∧
      LipschitzOnWith ell (w n) (ball (0 : SpaceModel) ρ) ∧ w n (a n)=b n ∧
      ∀ y∈ball (0 : SpaceModel) ρ,
      let j := actualGraphTiltedRepackImmersion (w n)
      let p := actualGraphVerticalPhysicalSlope (w n)
      let N := stationaryGraphNormalCoord (G (t n)) p
      (t n,j y)∈U ∧
      m≤actualGraphNativeFullJetPressure (G (t n)) (actualGraphFullJetDisplay (w n) y) ∧
      actualGraphImmersionMaximalGauge (G (t n)) j (N∘j) y=0 ∧
      let z := c30rLead14ReadTiltedRoom v base h (w n y,y)
      z.2=u (i n) z.1 ∧
      L (i n) z.1=c30rLead14SignedLapseAtJointJet G (actualGraphAffineTiltedKillingColumn v)
        (t n,actualGraphFullJetDisplay (w n) y))
    (bad : ∀ᶠ n in atTop,(c30rLead14ReadTiltedRoom v base h (w n (a n),a n)).1=q n) :
    Nonempty (C30RLead14PhysicalBadRoom u L i q x h) := by
  let Scept (d : ℝ) : SpaceTimeModel→ℝ×SpaceTimeModel := fun z=>(d,z)
  let W (d : ℝ) : Set SpaceTimeModel := Scept d ⁻¹' U
  let V : SpaceTimeModel→SpaceTimeModel := fun _=>eAxis 0
  let cov (j k : Ix4) : ℝ×SpaceTimeModel→ℝ := fun z=>G z.1 z.2 j k
  have Tc (d : ℝ) : ContDiff ℝ ∞ (Scept d) := contDiff_const.prodMk contDiff_id
  have Wo (d : ℝ) : IsOpen (W d) := Uo.preimage (Tc d).continuous
  have S' (d : ℝ) (z : SpaceTimeModel) (j k : Ix4) : G d z j k=G d z k j := by
    simpa only [Matrix.transpose_apply] using (congrFun (congrFun (S d z) j) k).symm
  have Wg (d : ℝ) (j k : Ix4) : ContDiffOn ℝ ∞ (cov j k ∘ Scept d) (W d) :=
    ContDiffOn.comp (gS j k) (Tc d).contDiffOn (fun _ p=>p)
  have Wd (d : ℝ) (z : SpaceTimeModel) (Z : z∈W d) : (G d z).det<0 := gD _ Z
  have Geo (d : ℝ) : ChartCone (G d) (W d) V ∧ ∀ z∈W d,MetricConnectionAt (G d) z :=
    c30rLead14_real_lorentz_coefficients_pay_their_own_geodesic_cone
      (G d) (W d) (Wo d) (Wg d) (fun z Z=>(Wd d z Z).ne) (S' d)
      (fun z Z=>F _ Z) V continuousOn_const (fun z Z=>T _ Z)
  let fullJet (n : ℕ) : SpaceModel→ActualGraphFullJet := actualGraphFullJetDisplay (w n)
  have chamberInput : ∀ᶠ n in atTop,
      LipschitzOnWith ell (w n) (ball (0:SpaceModel) ρ) ∧
      ContDiffOn ℝ 1 (w n) (ball (0:SpaceModel) ρ) ∧ w n (a n)=b n ∧
      ∀ y∈ball (0:SpaceModel) ρ,m≤actualGraphNativeFullJetPressure (G (t n)) (fullJet n y) :=
    data.mono (fun _ e=>⟨e.2.1,e.1.of_le (by simp),e.2.2.1,fun y Y=>(e.2.2.2 y Y).2.1⟩)
  obtain ⟨R,d,d₁,B,r,K,O,R0,R1,Rd,dd₁,d₁ρ,r0,Kc,Kv,Map,positive,FIT,tail⟩ :=
    c30rLead14_same_moving_actual_roots_fit_one_fixed_parameter_pressure_chamber_with_original_buffer
      G U Uo gS gD V s 0 0 at0 (S s _) (Geo s).1 (T _ at0) w ell ρ m ρ0 m0 t b a
      tL aL bL chamberInput
  obtain ⟨N,reach⟩ := eventually_atTop.mp (tail.and data)
  let sel : ℕ→ℕ := fun j=>N+j
  have sj (j : ℕ) : N≤sel j := Nat.le_add_right _ _
  have sl : Tendsto sel atTop atTop := tendsto_atTop_mono (fun j=>Nat.le_add_left _ _) tendsto_id
  -- Give each actual row its native type before invoking the metric
  -- law or filling the dependent room structure. This prevents the
  -- record elaborator from inferring geometry by matrix expansion.
  have buffered (j : ℕ) :
      t (sel j)∈closedBall s r ∧
      LipschitzOnWith ell (w (sel j)) (ball (0:SpaceModel) d₁) ∧
      ContDiffOn ℝ 1 (w (sel j)) (ball (0:SpaceModel) d₁) ∧
      (∀ y∈closedBall (0:SpaceModel) d,|w (sel j) y|≤B) ∧
      MapsTo (fullJet (sel j)) (closedBall (0:SpaceModel) d) K :=
    (reach (sel j) (sj j)).1
  have smooth (j : ℕ) : ContDiffOn ℝ ∞ (w (sel j)) (ball (0:SpaceModel) ρ) :=
    (reach (sel j) (sj j)).2.1
  have realGraph (j : ℕ) :
      ∀ y∈ball (0:SpaceModel) ρ,
        let wk := w (sel j)
        let g := G (t (sel j))
        let incl := actualGraphTiltedRepackImmersion wk
        let n := stationaryGraphNormalCoord g (actualGraphVerticalPhysicalSlope wk)
        (t (sel j),incl y)∈U ∧ m≤actualGraphNativeFullJetPressure g (fullJet (sel j) y) ∧
          actualGraphImmersionMaximalGauge g incl (n∘incl) y=0 ∧
          let z := c30rLead14ReadTiltedRoom v base h (wk y,y)
          z.2=u (i (sel j)) z.1 ∧
            L (i (sel j)) z.1=c30rLead14SignedLapseAtJointJet G (actualGraphAffineTiltedKillingColumn v)
              (t (sel j),fullJet (sel j) y) :=
    (reach (sel j) (sj j)).2.2.2.2
  have sub : ball (0 : SpaceModel) (R/4)⊆ball 0 ρ :=
    ball_subset_ball (by linarith only [R0,Rd,dd₁,d₁ρ])
  have supportSub : ball (0 : SpaceModel) d⊆ball 0 ρ :=
    ball_subset_ball (dd₁.trans d₁ρ).le
  have ownLorentz (z : ℝ×SpaceTimeModel) (Z : z∈U) :
      ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀ a b,
        actualFillingPair4 (G z.1 z.2) a b=graphMinkowskiPair (J a) (J b) := by
    obtain ⟨J,E⟩ := F z Z
    refine ⟨J,fun a b=>?_⟩
    have eq : actualFillingPair4 (G z.1 z.2) a b=chartB (G z.1) z.2 a b :=
      c30rLead14_filling_pair_reads_the_same_symmetric_written_matrix (G z.1) z.2 a b (S' z.1 z.2)
    exact eq.trans (E a b)
  have dim : Module.finrank ℝ SpaceTimeModel=4 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))=4
    simp
  have nondeg (z : SpaceTimeModel) (Z : z∈W s)
      (u : SpaceTimeModel) (H : ∀ a,chartB (G s) z a u=0) : u=0 :=
    c30rLead14_written_metric_has_no_kernel (G s) z u (Wd s z Z).ne H
  have weak (j : ℕ) (φ : SpaceModel→ℝ) (φS : ContDiff ℝ ∞ φ)
      (φsupp : tsupport φ⊆ball (0:SpaceModel) d) :
      (∫ y,stationaryGraphWeakIntegrand
        (fun y l=>actualGraphVerticalFrozenJetFlux (G (t (sel j))) l.succ (fullJet (sel j) y))
        (actualGraphVerticalOriginalLowerSource (G (t (sel j)))∘fullJet (sel j)) φ y)=0 := by
    let k := sel j
    let g : Cov2 := G (t k)
    let wk : SpaceModel→ℝ := w k
    let incl : SpaceModel→SpaceTimeModel := actualStationaryGraphWrittenInclusion wk
    let slope : SpaceTimeModel→Ix3→ℝ := actualGraphVerticalPhysicalSlope wk
    let n : SpaceTimeModel→SpaceTimeModel := stationaryGraphNormalCoord g slope
    let V₀ : Opens SpaceModel := ⟨ball (0 : SpaceModel) ρ,isOpen_ball⟩
    have I : incl=actualGraphTiltedRepackImmersion wk := rfl
    have pS : HasCompactSupport φ := (isCompact_closedBall (0 : SpaceModel) d).of_isClosed_subset
      (isClosed_tsupport φ) (φsupp.trans ball_subset_closedBall)
    have test : SmoothLocalTest V₀ φ := ⟨φS,pS,φsupp.trans supportSub⟩
    have surf : MapsTo incl V₀ (W (t k)) := by
      intro y Y
      change (t k,incl y)∈U
      rw [I]
      exact (realGraph j y Y).1
    have pressure (y : SpaceModel) (Y : y∈V₀) : 0<stationaryGraphPressure g slope (incl y) := by
      rw [I,c30rLead14_true_tilted_pressure_is_the_actual_full_jet_read]
      exact m0.trans_le (realGraph j y Y).2.1
    have shape (y : SpaceModel) (Y : y∈V₀) : actualGraphImmersionMaximalGauge g incl (n∘incl) y=0 := by
      rw [I]
      exact (realGraph j y Y).2.2.1
    have gS₀ (i l : Ix4) : ContDiffOn ℝ ∞ (fun z=>g z i l) (W (t k)) := Wg (t k) i l
    have gD₀ (z : SpaceTimeModel) (Z : z∈W (t k)) : (g z).det<0 := Wd (t k) z Z
    have gG : ChartCone g (W (t k)) V ∧ ∀ z∈W (t k),MetricConnectionAt g z := Geo (t k)
    exact c30rLead14_actual_maximal_tilted_graph_pays_the_same_native_weak_tests
      g wk V₀ (W (t k)) (Wo (t k)) (smooth j) gS₀
      (fun z _=>S (t k) z) gD₀ gG.2 V gG.1 surf pressure shape φ test
  have same : ∀ᶠ j in atTop,∀ y∈ball (0:SpaceModel) (R/4),
      let z := c30rLead14ReadTiltedRoom v base h (w (sel j) y,y)
      z.2=u (i (sel j)) z.1 :=
    Eventually.of_forall (fun j y Y=>(realGraph j y (sub Y)).2.2.2.1)
  have lapse : ∀ᶠ j in atTop,∀ y∈ball (0:SpaceModel) (R/4),
      let z := c30rLead14ReadTiltedRoom v base h (w (sel j) y,y)
      L (i (sel j)) z.1=c30rLead14SignedLapseAtJointJet G (actualGraphAffineTiltedKillingColumn v)
        (t (sel j),fullJet (sel j) y) :=
    Eventually.of_forall (fun j y Y=>(realGraph j y (sub Y)).2.2.2.2)
  exact ⟨{
    sel := sel, selAtTop := sl, tilt := v, base := base, baseCont := baseC, baseOrigin := base0
    G := G, U := U, Uo := Uo, Os := O, gSmooth := gS, gDet := gD, gSym := S
    gLorentz := ownLorentz, eventRoom := Map, pressure := positive
    t := t∘sel, s := s, tLim := tL.comp sl, P := closedBall s r, pCompact := isCompact_closedBall _ _
    tP := fun j=>(buffered j).1, sP := mem_closedBall_self r0.le
    K := K, kCompact := Kc, kConvex := Kv, chamber := FIT
    V := V, cone := (Geo s).1, conn := (Geo s).2, frameDim := dim
    nondegenerate := nondeg, timeAxis := fun y Y=>T (s,y) Y, stationary := stat
    R := R, radiiPos := R0, radiiLe := R1, d := d, d₁ := d₁, bigRoom := Rd, buffer := dd₁,
    B := B, ell := ell, w := w∘sel, wC := fun j=>(buffered j).2.2.1,
    wLip := fun j=>(buffered j).2.1, wBound := fun j=>(buffered j).2.2.2.1,
    wJet := fun j=>(buffered j).2.2.2.2, weak := weak, same := same, lapse := lapse,
    moving := a∘sel, movingLim := aL.comp sl, isBadRoot := sl.eventually bad
  }⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_classical_maximal_regraphs_pay_their_own_physical_bad_room
