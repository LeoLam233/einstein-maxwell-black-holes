import C30RTod5TheSameCofinalSharpGraphNowPaysItsUnchangedStationaryPressureSlopesAndOrientedChordsR5
import C30RTod5TheActualCofinalSourceGraphsProduceTheirFullOriginalNativeMaximalRoomR6

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- Reading a genuine native room after a further subsequence is
still reading actual graph heights of the original cofinal
sequence. This does not choose a new physical limit or chart. -/
def C30RTod5CofinalOriginalFirstJetRoom.return_after_further_tail
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (s : ℝ) (u : ℕ→C30RBase H→ℝ) (d i : ℕ→ℕ) (p : C30RBase H)
    (im : StrictMono i) (R : C30RTod5CofinalOriginalFirstJetRoom D Q s u (d∘i) p) :
    C30RTod5CofinalOriginalFirstJetRoom D Q s u d p where
  native :=
    { V := R.native.V
      openV := R.native.openV
      point := R.native.point
      inside := R.native.inside
      w := R.native.w
      smooth := R.native.smooth
      equation := R.native.equation
      read := by
        intro y Y
        obtain ⟨k,a,kL,aL,lim⟩ := R.native.read y Y
        exact ⟨i∘k,a,im.tendsto_atTop.comp kL,aL,lim⟩ }
  select := i∘R.select
  selectMono := im.comp R.selectMono
  centerJet := R.centerJet

private theorem c30rTod5_one_true_timelike_axis_allows_its_own_future_Lorentz_frame
    (G : Cov2) (z W : SpaceTimeModel) (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (F : ∀ a b,chartB G z a b=graphMinkowskiPair (J a) (J b))
    (T : chartB G z W W<0) :
    ∃ F₀ : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      (∀ a b,chartB G z a b=graphMinkowskiPair (F₀ a) (F₀ b)) ∧ 0<F₀ W 0 := by
  have nonzero : J W 0≠0 := by
    intro zero
    rw [F,graphMinkowskiPair,zero,mul_zero,neg_zero,zero_add] at T
    exact (not_lt_of_ge (Finset.sum_nonneg (fun i _=>mul_self_nonneg ((J W) i.succ)))) T
  by_cases h : 0<J W 0
  · exact ⟨J,F,h⟩
  · let K : SpaceTimeModel≃L[ℝ]SpaceTimeModel := J.trans (ContinuousLinearEquiv.neg ℝ)
    have k (w : SpaceTimeModel) : K w= -(J w) := by
      simp only [K,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.neg_apply]
    refine ⟨K,?_ ,?_⟩
    · intro a b
      rw [F,k,k]
      simp only [graphMinkowskiPair,PiLp.neg_apply,neg_mul_neg]
    · rw [k,PiLp.neg_apply]
      exact neg_pos.mpr ((lt_or_eq_of_le (le_of_not_gt h)).resolve_right nonzero)

/-- Direct passage from the original finite sharp graphs and their
own fixed comparison room to actual moving R11 germs on the
cofinal sequence. Both local tail continuity and the smooth
original maximal room now come from the *same* real finite
solutions. No independently specified family of limiting
derivatives or equations is present. -/
theorem c30rTod5_one_original_sharp_comparison_room_produces_all_its_cofinal_native_first_jet_limits
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H) (p : C30RBase H)
    (Y : ℕ→Type*) [∀ n,TopologicalSpace (Y n)] [∀ n,T2Space (Y n)]
    [∀ n,ChartedSpace SpaceModel (Y n)] [∀ n,IsManifold CutModel ∞ (Y n)]
    (A : ∀ n,ActualSpatialMetricAtlas (Y n)) (F : ∀ n,ActualFillingNativeADMAtlas (A n))
    (b : ∀ n,Y n) (h : ∀ n,Y n→ᵇℝ)
    (t : ℕ→ℝ) (s : ℝ) (ss : s∈Icc (0:ℝ) 1) (tL : Tendsto t atTop (𝓝 s))
    (u : ℕ→C30RBase H→ℝ)
    (C : ∀ n q,ContDiffOn ℝ ∞ (h n∘((A n).chart q).symm) ((A n).chart q).target)
    (P : ∀ n,(F n).pressureAdmissible (t n) (h n))
    (Z : ∀ n,actualFillingCompactADMPhysicalResidual (A n) (F n) (t n) (h n)=0)
    (V : Set SpaceModel) (Vo : IsOpen V) (N : ℕ) (lo hi : ℝ) :
    letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    let x := c30rModelCenter H p
    let w := fun n=>c30rNativeHeight H (u n) p
    let G := fun t=>c30rGSharpFromOriginal D Q p t
    V⊆(extChartAt CutModel p).target →
    (s=1 ∨ ∀ y∈V,∀ v : SpaceModel→ℝ,c30rOriginalF H (c30rLocalGraphInSpacetime D p v y)<1) →
    (∀ n≥N,∀ y∈V,w n y∈Icc lo hi) →
    (∀ n≥N,V⊆((A n).chart (b n)).target) →
    (∀ n≥N,EqOn (w n) (h n∘((A n).chart (b n)).symm) V) →
    (∀ n≥N,∀ a y,y∈V→G (t n) (actualAxisRepack.symm (a,y))=
      (F n).metricAt (t n) (b n) (actualAxisRepack.symm (a,y))) →
    Nonempty (C30RTod5SharpCoreComparisonOrbitRoom G t w s x V N) →
    (∃ a b : ℝ,∀ᶠ n in atTop,u n p∈Icc a b) ∧
    (∀ ε>0,∃ N : ℕ,∀ᶠ q in 𝓝 p,∀ n≥N,dist (u n q) (u n p)<ε) ∧
    ∀ d : ℕ→ℕ,StrictMono d→Nonempty (C30RTod5CofinalOriginalFirstJetRoom D Q s u d p) := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
  intro x w G Vt regular Hh CH HH GH room
  obtain ⟨R⟩ := room
  let e := extChartAt CutModel p
  have ep : p∈e.source := mem_extChartAt_source p
  have xval (n : ℕ) : w n x=u n p := by
    change u n (e.symm (e p))=u n p
    rw [e.left_inv ep]
  have root : ∀ᶠ n in atTop,u n p∈Icc lo hi :=
    (eventually_ge_atTop N).mono (fun n nN=>(xval n) ▸ Hh n nN x (R.sub R.xV))
  obtain ⟨ρ,ell,m,M,ρp,mp,_,ρR,slopes⟩ :=
    c30rTod5_the_actual_cofinal_sharp_heights_pay_their_own_unrotated_lipschitz_pressure_and_future_conormal_price
      Y A F b h t t s tL G w C P Z V Vo x N lo hi Hh CH HH GH R
  have ρV : ball x ρ⊆V := ρR.trans R.sub
  have reads : ∀ᶠ n in atTop,∃ q : Y n,ball x ρ⊆((A n).chart q).target ∧
      EqOn (w n) (h n∘((A n).chart q).symm) (ball x ρ) ∧
      ∀ a y,y∈ball x ρ→G (t n) (actualAxisRepack.symm (a,y))=
        (F n).metricAt (t n) q (actualAxisRepack.symm (a,y)) := by
    filter_upwards [eventually_ge_atTop N] with n N₀
    exact ⟨b n,ρV.trans (CH n N₀),(HH n N₀).mono ρV,fun a y Y=>GH n N₀ a y (ρV Y)⟩
  let c := ((ell:NNReal):ℝ)
  have ec : ContinuousAt (e : C30RBase H→SpaceModel) p :=
    (continuousOn_extChartAt (I:=CutModel) p).continuousAt ((isOpen_extChartAt_source p).mem_nhds ep)
  have near : ∀ᶠ q in 𝓝 p,e q∈ball x ρ :=
    ec.tendsto.eventually (ball_mem_nhds (e p) ρp)
  obtain ⟨M₀,R₀⟩ := eventually_atTop.mp slopes
  have oldL : ∀ᶠ q in 𝓝 p,∀ n≥M₀,dist (u n q) (u n p)≤c*dist (e q) (e p) := by
    filter_upwards [(isOpen_extChartAt_source p).eventually_mem ep,near] with q Q E
    intro n H
    have h := (R₀ n H).1.dist_le_mul (e q) E x (mem_ball_self ρp)
    change dist (u n (e.symm (e q))) (u n (e.symm (e p)))≤c*dist (e q) (e p) at h
    rwa [e.left_inv Q,e.left_inv ep] at h
  refine ⟨⟨lo,hi,root⟩,
    c30rTod5_unchanged_native_chart_slope_pays_its_local_tail_height_control u p e
      ec M₀ c oldL,?_⟩
  intro d dm
  obtain ⟨N₁,B⟩ := eventually_atTop.mp (dm.tendsto_atTop.eventually root)
  let j := fun n : ℕ=>N₁+n
  have jm : StrictMono j := fun a b h=>Nat.add_lt_add_left h N₁
  obtain ⟨a,_,i,im,lim⟩ := isCompact_Icc.tendsto_subseq
    (x:=fun n=>u (d (j n)) p) (fun n=>B (j n) (Nat.le_add_right _ _))
  let k := j∘i
  have km : StrictMono k := jm.comp im
  have bm : StrictMono (d∘k) := dm.comp km
  let U := R.J×ˢ((fun z : SpaceTimeModel=>(actualAxisRepack z).2) ⁻¹' R.V)
  have Uo : IsOpen U := R.openJ.prod (R.openV.preimage (continuous_snd.comp actualAxisRepack.continuous))
  let q := actualAxisRepack.symm (a,x)
  let T := actualAxisRepack.symm ((1:ℝ),R.v)
  have Q₀ : (s,q)∈U := by
    refine ⟨R.sJ,?_⟩
    change (actualAxisRepack (actualAxisRepack.symm (a,x))).2∈R.V
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using R.xV
  have actual (z : ℝ×SpaceTimeModel) (Z : z∈U) :
      (G z.1 z.2).det<0 ∧ (G z.1 z.2).transpose=G z.1 z.2 ∧
        ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀ a b,chartB (G z.1) z.2 a b=graphMinkowskiPair (J a) (J b) := by
    simpa only [Prod.eta,ContinuousLinearEquiv.symm_apply_apply] using
      R.real z.1 Z.1 (actualAxisRepack z.2).2 Z.2 (actualAxisRepack z.2).1
  have tw : chartB (G s) q T T<0 :=
    (R.time s R.sJ x R.xV a).1.trans_lt (neg_lt_zero.mpr (sq_pos_of_pos R.δ0))
  obtain ⟨J,BJ⟩ := (actual (s,q) Q₀).2.2
  obtain ⟨J₀,JJ,Jtime⟩ := c30rTod5_one_true_timelike_axis_allows_its_own_future_Lorentz_frame (G s) q T J BJ tw
  have frame (z : ℝ×SpaceTimeModel) (Z : z∈U) :
      ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,actualFillingPair4 (G z.1 z.2) a b=graphMinkowskiPair (J a) (J b) := by
    obtain ⟨J,A⟩ := (actual z Z).2.2
    exact ⟨J,fun a b=>(c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator
      (G z.1) z.2 a b (actual z Z).2.1).trans (A a b)⟩
  have Jpair (a b : SpaceTimeModel) :
      actualFillingPair4 (G s q) a b=graphMinkowskiPair (J₀ a) (J₀ b) :=
    (c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator (G s) q a b
      (actual (s,q) Q₀).2.1).trans (JJ a b)
  have heightLimit : Tendsto (fun n=>w ((d∘k) n) x) atTop (𝓝 a) :=
    lim.congr' (Eventually.of_forall (fun n=>(xval ((d∘k) n)).symm))
  obtain ⟨R₀⟩ :=
    c30rTod5_a_real_cofinal_sequence_and_its_native_pressure_price_produce_its_actual_returned_maximal_room
      D Q p Y A F t s ss tL h u (d∘k) bm (fun n p=>(C n p).of_le (by simp)) P Z
      U Uo R.jet (fun z Z=>(actual z Z).1) (fun z Z=>(actual z Z).2.1) frame
      a Q₀ heightLimit T J₀ Jpair tw Jtime ρ m M ell ρp mp (ρV.trans Vt)
      (regular.imp id (fun f y Y v=>f y (ρV Y) v))
      (bm.tendsto_atTop.eventually slopes) (bm.tendsto_atTop.eventually reads)
  exact ⟨C30RTod5CofinalOriginalFirstJetRoom.return_after_further_tail D Q s u d k p km R₀⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_one_original_sharp_comparison_room_produces_all_its_cofinal_native_first_jet_limits
