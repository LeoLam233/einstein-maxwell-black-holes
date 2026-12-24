import C30RLead14FiniteTiltPaysGeometryR2
import C30RLead14JointActualTiltR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

-- Keep these four already proved physical operations as typed atoms during
-- elaboration. The proof uses their original exact interface, not a
-- normalization of all their matrix entries under every dependent let.
attribute [local irreducible] chartB stationaryGraphNormalCoord
  actualGraphNativeFullJetPressure actualGraphImmersionMaximalGauge

set_option maxHeartbeats 0 in
/-- True finite old graphs first select a family of real implicit
regraphs, then their own pressures, exact old graph points, old signed
lapses and maximal traces are read on that same fixed ball. No
independent limiting graph, positive old lapse floor, uniform slope
of the old graphs, or weak-form equation is passed into this theorem. -/
theorem c30rLead14_true_finite_original_graphs_produce_their_common_maximal_tilted_sequences
    (G : ℝ→Cov2) (U : Set (ℝ×SpaceTimeModel)) (Uo : IsOpen U)
    (gS : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) U)
    (gD : ∀ z∈U,(G z.1 z.2).det<0) (gSym : ∀ s z,(G s z).transpose=G s z)
    (F : ∀ z∈U,∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,chartB (G z.1) z.2 a b=graphMinkowskiPair (J a) (J b))
    (v : SpaceModel)
    (time : ∀ z∈U,chartB (G z.1) z.2 (actualAxisRepack.symm (1,v))
      (actualAxisRepack.symm (1,v))<0)
    (t : ℕ→ℝ) (u : ℕ→SpaceModel→ℝ) (O : Set SpaceModel)
    (a : ℕ→SpaceModel) (b : ℕ→ℝ)
    (R T A M B δ : ℝ) (R0 : 0<R) (T0 : 0<T) (A0 : 0≤A) (M0 : 0≤M) (B0 : 0≤B) (δ0 : 0<δ)
    (aL : Tendsto a atTop (𝓝 0)) (bL : Tendsto b atTop (𝓝 0))
    (uS : ∀ n y,y∈O→ContDiffAt ℝ ∞ (u n) y)
    (maps : MapsTo (Prod.fst∘c30rLead14FixedTiltRead v 0)
      (Icc (-T) T×ˢball (0 : SpaceModel) R) O)
    (roots : ∀ᶠ n in atTop,(c30rLead14FixedTiltRead v 0 (b n,a n)).2=
      u n (c30rLead14FixedTiltRead v 0 (b n,a n)).1)
    (Wb : actualGraphWrittenCoordinateBound B (actualAxisRepack.symm (1,v)))
    (orig : ∀ᶠ n in atTop,∀ y∈O,
      let j := actualGraphTiltedRepackImmersion (u n)
      let p := actualGraphVerticalPhysicalSlope (u n)
      let N := stationaryGraphNormalCoord (G (t n)) p
      C30RLead14OneActualOldGraphNormalPrice (G (t n)) (u n) v y A M δ ∧
      (t n,j y)∈U ∧ actualGraphImmersionMaximalGauge (G (t n)) j (N∘j) y=0) :
    let P := c30rLead14TiltWritten v
    let V := c30rLead14JointTiltEvent 0 P ⁻¹' U
    let H := fun s=>nullFluxBoxMetric (G s) 0 P
    ∃ (w : ℕ→SpaceModel→ℝ) (ell : NNReal) (ρ m : ℝ),0<ρ∧0<m ∧
      ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (w n) (ball (0 : SpaceModel) ρ)∧
      LipschitzOnWith ell (w n) (ball (0 : SpaceModel) ρ)∧w n (a n)=b n∧
      ∀ y∈ball (0 : SpaceModel) ρ,
      let j := actualGraphTiltedRepackImmersion (w n)
      let p := actualGraphVerticalPhysicalSlope (w n)
      let N := stationaryGraphNormalCoord (H (t n)) p
      let z := c30rLead14TrueTiltSpaceProjection v (w n) y
      let x := actualGraphTiltedRepackImmersion (u n) z
      let N₀ := stationaryGraphNormalCoord (G (t n)) (actualGraphVerticalPhysicalSlope (u n)) x
      (t n,j y)∈V ∧
      m≤actualGraphNativeFullJetPressure (H (t n)) (actualGraphFullJetDisplay (w n) y) ∧
      actualGraphImmersionMaximalGauge (H (t n)) j (N∘j) y=0 ∧
      z∈O ∧ w n y=u n z ∧
      c30rLead14SignedLapseAtJointJet H (actualGraphAffineTiltedKillingColumn v)
        (t n,actualGraphFullJetDisplay (w n) y)= -chartB (G (t n)) x N₀ (eAxis 0) := by
  classical
  intro P V H
  obtain ⟨Vo,Vs,Vd,Vsym,FM,VT⟩ :=
    c30rLead14_real_affine_pullback_family_keeps_its_exact_lorentz_room G U Uo gS gD gSym F v 0 time
  let Gt : ℕ→Cov2 := fun n=>G (t n)
  have priced : ∀ᶠ n in atTop,∀ y∈O,C30RLead14OneActualOldGraphNormalPrice (Gt n) (u n) v y A M δ := by
    filter_upwards [orig] with n e
    intro y Y
    exact (e y Y).1
  obtain ⟨ell,r,r0,rec⟩ :=
    c30rLead14_original_maximal_graph_normals_pay_the_same_fixed_affine_regraph
      u Gt O v a b (0:SpaceModel) R T A M δ R0 T0 A0 M0 δ0 aL bL uS maps roots priced
  let Pred (n : ℕ) (w : SpaceModel→ℝ) :=
    ContDiffOn ℝ ∞ w (ball (0:SpaceModel) r) ∧
    LipschitzOnWith ell w (ball (0:SpaceModel) r)∧w (a n)=b n ∧
    ∀ y∈ball (0:SpaceModel) r,(c30rLead14FixedTiltRead v 0 (w y,y)).2=
      u n (c30rLead14FixedTiltRead v 0 (w y,y)).1∧|w y|<T/2
  have ex : ∀ᶠ n in atTop,∃ w,Pred n w := rec.mono (fun n ⟨w,hc,hl,_,hr,hs,_⟩=>⟨w,hc,hl,hr,hs⟩)
  let w (n : ℕ) : SpaceModel→ℝ := if f : ∃ w,Pred n w then Classical.choose f else 0
  let ρ := min r R
  let L := 1+16*A*M*B
  have L0 : 0<L := by dsimp only [L]; positivity
  let m := (L⁻¹)^2
  have m0 : 0<m := sq_pos_of_pos (inv_pos.mpr L0)
  have ρ0 : 0<ρ := lt_min r0 R0
  have ρr : ball (0:SpaceModel) ρ⊆ball 0 r := ball_subset_ball (min_le_left _ _)
  have ρR : ball (0:SpaceModel) ρ⊆ball 0 R := ball_subset_ball (min_le_right _ _)
  refine ⟨w,ell,ρ,m,ρ0,m0,?_⟩
  filter_upwards [ex,orig] with n ne og
  have dw : Pred n (w n) := by
    simpa only [w,dif_pos ne] using Classical.choose_spec ne
  let D := ball (0:SpaceModel) ρ
  let ta : SpaceTimeModel→ℝ×SpaceTimeModel := fun z=>(t n,z)
  let U₀ : Set SpaceTimeModel := ta ⁻¹' U
  let V₀ : Set SpaceTimeModel := ta ⁻¹' V
  have oU : IsOpen U₀ := Uo.preimage (continuous_const.prodMk continuous_id)
  have oV : IsOpen V₀ := (show IsOpen V from Vo).preimage (continuous_const.prodMk continuous_id)
  have S₀ (z : SpaceTimeModel) (i l : Ix4) : G (t n) z i l=G (t n) z l i :=
    (congrFun (congrFun (gSym (t n) z) i) l).symm
  let Gcoef (i j : Ix4) : ℝ×SpaceTimeModel→ℝ := fun z=>G z.1 z.2 i j
  let Hcoef (i j : Ix4) : ℝ×SpaceTimeModel→ℝ := fun z=>H z.1 z.2 i j
  have tac : ContDiff ℝ ∞ ta := contDiff_const.prodMk contDiff_id
  have coeff (i j : Ix4) : ContDiffOn ℝ ∞ (Gcoef i j ∘ ta) U₀ :=
    ContDiffOn.comp (gS i j) tac.contDiffOn (fun _ r=>r)
  have coeff' (i j : Ix4) : ContDiffOn ℝ ∞ (Hcoef i j ∘ ta) V₀ :=
    ContDiffOn.comp (Vs i j) tac.contDiffOn (fun _ r=>r)
  let obs : SpaceTimeModel→SpaceTimeModel := fun _=>actualAxisRepack.symm (1,v)
  have oldSlotSmooth (i k : Ix4) : ContDiffOn ℝ ∞ (fun z=>Gt n z i k) U₀ := coeff i k
  have oldSlotNondegenerate (z : SpaceTimeModel) (Z : z∈U₀) : (Gt n z).det≠0 :=
    (gD (ta z) Z).ne
  have oldSlotFrame (z : SpaceTimeModel) (Z : z∈U₀) :
      ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,chartB (Gt n) z a b=graphMinkowskiPair (J a) (J b) := F (ta z) Z
  have oldSlotFuture (z : SpaceTimeModel) (Z : z∈U₀) : chartB (Gt n) z (obs z) (obs z)<0 :=
    time (ta z) Z
  have pair : ChartCone (Gt n) U₀ obs ∧ ∀ z∈U₀,MetricConnectionAt (Gt n) z :=
    c30rLead14_real_lorentz_coefficients_pay_their_own_geodesic_cone
      (Gt n) U₀ oU oldSlotSmooth oldSlotNondegenerate S₀ oldSlotFrame obs continuousOn_const oldSlotFuture
  obtain ⟨cone,conn⟩ := pair
  have all (y : SpaceModel) (Y : y∈D) :
      let z := c30rLead14TrueTiltSpaceProjection v (w n) y
      z∈O∧w n y=u n z := by
    have wT : |w n y|≤T := ((dw.2.2.2 y (ρr Y)).2.trans (half_lt_self T0)).le
    let N := c30rLead14FixedTiltRead v 0 (w n y,y)
    have our : N.1∈O := maps ⟨abs_le.mp wT,ρR Y⟩
    have U : N.2=u n N.1 := (dw.2.2.2 y (ρr Y)).1
    have first : N.1=c30rLead14TrueTiltSpaceProjection v (w n) y := by
      change (0:SpaceModel)+(y+w n y • v)=y+w n y • v
      exact zero_add _
    have second : N.2=w n y := by
      change (0:ℝ)+w n y=w n y
      exact zero_add _
    refine ⟨first ▸ our,?_⟩
    exact second.symm.trans (U.trans (congrArg (u n) first))
  refine ⟨dw.1.mono ρr,dw.2.1.mono ρr,dw.2.2.1,?_⟩
  intro y Y
  intro j p N z x N₀
  obtain ⟨zO,same⟩ := all y Y
  let oldP : SpaceModel → SpaceModel := c30rLead14TrueTiltSpaceProjection v (w n)
  have nearRoots : w n=ᶠ[𝓝 y] (fun q=>u n (oldP q)) :=
    (isOpen_ball.eventually_mem Y).mono (fun q Q=>(all q Q).2)
  have E : C30RLead14OneActualOldGraphNormalPrice (Gt n) (u n) v (oldP y) A M δ :=
    (og z zO).1
  have oldU : (t n,x)∈U := (og z zO).2.1
  have max : actualGraphImmersionMaximalGauge (Gt n) (actualGraphTiltedRepackImmersion (u n))
    (stationaryGraphNormalCoord (Gt n) (actualGraphVerticalPhysicalSlope (u n))∘
      actualGraphTiltedRepackImmersion (u n)) (oldP y)=0 :=
    (og z zO).2.2
  have point : P (j y)=x :=
    (c30rLead14_written_implicit_affine_graph_is_the_same_original_immersion_germ
      v (u n) (w n) y nearRoots).eq_of_nhds
  have atV : (t n,j y)∈V := by
    change (t n,0+P (j y))∈U
    rw [zero_add,point]
    exact oldU
  have jet : MetricJetAt (H (t n)) (j y) :=
    fun i l=>((coeff' i l).contDiffAt (oV.mem_nhds atV)).differentiableAt (by simp)
  have d' : IsUnit ((H (t n) (j y)).det) := isUnit_iff_ne_zero.mpr (Vd _ atV).ne
  have hh : ContDiffOn ℝ 2 (w n) D := (dw.1.mono ρr).of_le (by simp)
  have oldHere : x∈U₀ := oldU
  have oldDet : ((Gt n) x).det<0 := gD (ta x) oldU
  have newSym : (H (t n) (j y)).transpose=H (t n) (j y) := Vsym (t n) (j y)
  have u₂ : ContDiffAt ℝ 2 (u n) z := (uS n z zO).of_le (by simp)
  have exactPhysical :
      m≤actualGraphNativeFullJetPressure (H (t n)) (actualGraphFullJetDisplay (w n) y) ∧
      -chartB (H (t n)) (j y) (N (j y)) (actualGraphAffineTiltedKillingColumn v)=
        -chartB (Gt n) x N₀ (eAxis 0) ∧
      actualGraphImmersionMaximalGauge (H (t n)) j (N∘j) y=0 :=
    c30rLead14_one_original_graph_price_pays_pressure_lapse_and_classical_maximality_of_its_own_tilt
      (Gt n) v (u n) (w n) D isOpen_ball y Y hh u₂
      (fun q Q=>(all q Q).2) S₀ U₀ oU obs cone conn oldHere oldDet A M B δ A0 M0 B0 δ0 E Wb
      jet d' newSym max
  refine ⟨atV,exactPhysical.1,exactPhysical.2.2,zO,same,?_⟩
  have live : c30rLead14SignedLapseAtJointJet H (actualGraphAffineTiltedKillingColumn v)
      (t n,actualGraphFullJetDisplay (w n) y)=
      -chartB (H (t n)) (j y) (N (j y)) (actualGraphAffineTiltedKillingColumn v) :=
    c30rLead14_native_jet_lapse_is_the_true_classical_tilted_normal H (t n) v (w n) y
  exact live.trans exactPhysical.2.1

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_true_finite_original_graphs_produce_their_common_maximal_tilted_sequences
