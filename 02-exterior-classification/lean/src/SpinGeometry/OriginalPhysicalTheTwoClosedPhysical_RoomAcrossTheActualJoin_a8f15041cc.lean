import C30RSeatSpin.OriginalPhysicalOneTrueNativeChartTransfersTheSameLateCoreAngleToTheLiteralTemporalJoin
import C30RTod5TheActualSharpsOwnOrientedClockGivesThePositiveIntrinsicComparisonAngleR4

/-! A true interface between the measured closed joined band and the
two measured closed cores needs no additional uniform open-rim
estimate. On a genuine compact chart ball, intersect its core part
with the closed existing cores, transfer that estimate to the
literal time of the join, and combine it with the existing band
estimate on the other points of the very same ball. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix Metric ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [CompactSpace B] [Nonempty B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

private theorem literal_join_time_derivative (z : SpaceTimeModel) :
    fderiv ℝ (c30rTod5TrueComparisonClock (fun _ : SpaceModel=>0) 0) z=axisRead 0 := by
  have E : c30rTod5TrueComparisonClock (fun _ : SpaceModel=>0) 0 = (axisRead 0 : SpaceTimeModel→ℝ) := by
    funext q
    change axisRead 0 q-0+0=_
    rw [sub_zero,add_zero]
  rw [E,ContinuousLinearMap.fderiv]

theorem c30rTod2_the_same_two_closed_physical_estimates_give_a_true_native_observer_room_across_every_original_join_without_an_open_rim_price
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (δ : ℝ)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (joint : ∀ p a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 a b)
      (Icc δ (1:ℝ)×ˢ(A.chart p).target))
    (C : ∀ r∈Icc δ (1:ℝ),C30RTod5PhysicalFutureAffineColumn A F r)
    (Lor : ∀ r∈Icc δ (1:ℝ),∀ p y,y∈(A.chart p).target→
      ∃ I : SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀ a b,
        actualFillingPair4 (F.G r p y) a b=graphMinkowskiPair (I a) (I b))
    (initial : ∀ r (R : r∈Icc δ (1:ℝ)),∃ p : B,
      let y := A.chart p p
      let G := (F.nativeSharp r).metricAt 0 p
      let z := actualFillingNativeADMRead p y
      let W := actualAxisRepack.symm ((1:ℝ),(C r R).v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0)
    (s : Icc δ (1:ℝ)) (t : ℕ→Icc δ (1:ℝ)) (ts : Tendsto t atTop (𝓝 s))
    (x₀ : B) (u : ℕ→B→ᵇℝ)
    (U : ∀ n,C30RTod5ActualNormalizedSharpZero F x₀ (t n).val (u n))
    (Core Band V : Set B) (cc : IsClosed Core) (Vo : IsOpen V)
    (cover : ∀ x : B,x∈Core∨x∈Band)
    (time : ∀ r∈Icc δ (1:ℝ),∀ p y,y∈(A.chart p).target→(A.chart p).symm y∈V→((F.G r p y)⁻¹) 0 0<0)
    (w : B→ℝ) (wc : ∀ p,ContDiffOn ℝ 2 (w∘(A.chart p).symm) (A.chart p).target)
    (ε : ℝ) (εp : 0<ε)
    (wp : ∀ r∈Icc δ (1:ℝ),|r-s.val|<ε→∀ x∈Core,
      0<actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x (w∘(A.chart x).symm))
    (Nc Nb : ℕ) (Mc Mb : ℝ) (Mc₀ : 1≤Mc) (Mb₀ : 1≤Mb) :
    let uc := fun n p=>(contMDiffOn_iff_contDiffOn.mp ((U n).1.comp_contMDiffOn (he p))).of_le
      (show (2:ℕ∞ω)≤∞ by simp)
    let angle := fun (n : ℕ) (v : B→ℝ) (q : B)=>
      ((F.nativeSharp (t n).val).registerSameHeight 0 (u n) (uc n) (U n).2.2.1).writtenFixedComparisonAngle v q (A.chart q q)
    (∀ n≥Nc,∀ x∈Core,angle n w x∈Icc 1 Mc) →
    (∀ n≥Nb,∀ x∈Band,angle n (fun _=>0) x∈Icc 1 Mb) →
    ∀ p y,y∈(A.chart p).target→(A.chart p).symm y∈V→
      Nonempty (C30RTod5ObservedPhysicalComparisonChart A F s.val (fun n=>(t n).val) u p y) := by
  intro uc angle ac ab p y Y VY
  let e := A.chart p
  let V₀ := e.target ∩ e.symm ⁻¹' V
  have V₀o : IsOpen V₀ := e.isOpen_inter_preimage_symm Vo
  obtain ⟨ρ,ρp,buf⟩ := Metric.isOpen_iff.mp V₀o y ⟨Y,VY⟩
  let rad := ρ/2
  have rp : 0<rad := by dsimp only [rad]; linarith only [ρp]
  have rr : rad<ρ := by dsimp only [rad]; linarith only [ρp]
  let S := Metric.closedBall y rad
  have Ssub : S⊆V₀ := fun _ h=>buf (Metric.closedBall_subset_ball rr h)
  have St : S⊆e.target := fun _ h=>(Ssub h).1
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall y rad)
  let E := S∩e.symm ⁻¹' Core
  have Esub : E⊆e.target := fun _ q=>St q.1
  have Ec : IsCompact E := by
    have cv : Continuous (fun q : S=>e.symm q.val) :=
      continuousOn_iff_continuous_restrict.mp (e.continuousOn_symm.mono St)
    have zc : IsClosed {q : S|e.symm q.val∈Core} := cc.preimage cv
    have eq : (Subtype.val '' {q : S|e.symm q.val∈Core})=E := by
      ext a
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact ⟨q.property,hq⟩
      · intro h
        exact ⟨⟨a,h.1⟩,h.2,rfl⟩
    rw [←eq]
    exact zc.isCompact.image continuous_subtype_val
  let J := Icc δ (1:ℝ)∩Icc (s.val-ε/2) (s.val+ε/2)
  have Jc : IsCompact J := isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter isClosed_Icc) inter_subset_left
  have JB : J⊆Icc δ (1:ℝ) := inter_subset_left
  have jnear (r : ℝ) (R : r∈J) : |r-s.val|<ε := by
    refine abs_lt.mpr ⟨?_,?_⟩
    · linarith only [R.2.1,εp]
    · linarith only [R.2.2,εp]
  have tReal : Tendsto (fun n=>(t n).val) atTop (𝓝 s.val) :=
    by simpa only [Function.comp_def] using continuous_subtype_val.continuousAt.tendsto.comp ts
  have near : ∀ᶠ n in atTop,(t n).val∈Ioo (s.val-ε/2) (s.val+ε/2) :=
    tReal.eventually (Ioo_mem_nhds (by linarith only [εp]) (by linarith only [εp]))
  obtain ⟨N₀,late⟩ := eventually_atTop.mp near
  obtain ⟨M,M₀,transfer⟩ :=
    c30rTod2_the_same_centered_native_graph_transfers_its_late_reference_angle_to_its_literal_time_on_any_true_compact_overlap
      A F δ joint Lor p J Jc JB E Ec Esub w wc
      (fun r R b H=>time r (JB R) p b (Esub H) (Ssub H.1).2)
      (fun r R b H=>wp r (JB R) (jnear r R) (e.symm b) H.2) Mc Mc₀
  let K := e.source∩e ⁻¹' Metric.ball y rad
  have Ko : IsOpen K := e.isOpen_inter_preimage isOpen_ball
  have ky : e.symm y∈K := by
    refine ⟨e.map_target Y,?_⟩
    change e (e.symm y)∈Metric.ball y rad
    rw [e.right_inv Y]
    exact mem_ball_self rp
  have KV : K⊆V := by
    intro x X
    have I : e x∈S := Metric.ball_subset_closedBall X.2
    have h := (Ssub I).2
    change e.symm (e x)∈V at h
    rwa [e.left_inv X.1] at h
  have square (r : ℝ) (R : r∈Icc δ (1:ℝ)) (k : B) (z : SpaceModel)
      (Z : z∈(A.chart k).target) (VZ : (A.chart k).symm z∈V) :
      let G := (F.nativeSharp r).metricAt 0 k
      let a := actualFillingNativeADMRead k z
      0<graphActualClockSquare G (c30rTod5TrueComparisonClock (((fun _ : B=>0) : B→ℝ)∘(A.chart k).symm) 0) a := by
    intro G a
    let θ := c30rTod5TrueComparisonClock (fun _ : SpaceModel=>0) 0
    have cot : graphActualClockCovector θ a=graphActualClockCovector (axisRead 0) a := by
      unfold graphActualClockCovector chartPartial
      rw [literal_join_time_derivative,ContinuousLinearMap.fderiv]
    have E : graphActualClockSquare G θ a=graphActualClockSquare G (axisRead 0) a := by
      unfold graphActualClockSquare graphActualClockGradient
      rw [cot]
    change 0<graphActualClockSquare G θ a
    rw [E,c30rLead14_written_time_axis_square_is_the_true_inverse_slot,
      show G a=F.G r k z from F.nativeSharpReadsAllOriginalMetricSlots r 0 k z]
    exact neg_pos.mpr (time r R k z Z VZ)
  have hand (z : SpaceTimeModel) (v : SpaceModel) :
      0<fderiv ℝ (c30rTod5TrueComparisonClock (fun _ : SpaceModel=>0) 0) z
        (actualAxisRepack.symm ((1:ℝ),v)) := by
    rw [literal_join_time_derivative]
    change (0:ℝ)<(actualAxisRepack (actualAxisRepack.symm ((1:ℝ),v))).1
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact zero_lt_one
  let N := max N₀ (max Nc Nb)
  have bd (n : ℕ) (nn : N≤n) (q : B) (Q : q∈K) : angle n (fun _=>0) q∈Icc 1 (max M Mb) := by
    have nc : Nc≤n := (le_max_left Nc Nb).trans ((le_max_right N₀ _).trans nn)
    have nb : Nb≤n := (le_max_right Nc Nb).trans ((le_max_right N₀ _).trans nn)
    rcases cover q with H|H
    · have rq : (t n).val∈J := by
        have h := late n ((le_max_left N₀ _).trans nn)
        exact ⟨(t n).property,⟨h.1.le,h.2.le⟩⟩
      have Bq : e q∈E := ⟨Metric.ball_subset_closedBall Q.2,by
        change e.symm (e q)∈Core
        rwa [e.left_inv Q.1]⟩
      have u₀ := transfer (t n).val rq (u n) (uc n) (U n).2.2.1 (e q) Bq
      have same : e.symm (e q)=q := e.left_inv Q.1
      have up : angle n (fun _=>0) q≤M := by
        have read0 : angle n w (e.symm (e q))∈Icc 1 Mc := same.symm ▸ (ac n nc q H)
        exact same ▸ u₀ read0
      let ys := A.chart q q
      have Ys : ys∈(A.chart q).target := (A.chart q).map_source (A.memSource q)
      have Sq : (A.chart q).symm ys=q := (A.chart q).left_inv (A.memSource q)
      have o := c30rTod5_the_true_physical_future_column_orients_the_registered_comparison_angle_without_an_outer_angle_input
        A F (t n).val (C (t n).val (t n).property) (u n) (fun _=>0) (uc n)
        (fun _=>contDiffOn_const) (U n).2.2.1 (Lor (t n).val (t n).property)
        (initial (t n).val (t n).property) q ys Ys 0
        (square (t n).val (t n).property q ys Ys (Sq.symm ▸ KV Q))
        (hand (actualFillingNativeADMRead q ys) ((C (t n).val (t n).property).v q ys))
      rw [Sq] at o
      exact ⟨o,up.trans (le_max_left _ _)⟩
    · have h := ab n nb q H
      exact ⟨h.1,h.2.trans (le_max_right _ _)⟩
  let v := (C s.val s.property).v p y
  let z := actualFillingNativeADMRead p y
  exact c30rTod5_the_fixed_angle_of_one_actual_buffered_region_gives_its_own_native_compact_observation
    A F s.val (fun n=>(t n).val) u (fun _=>0) uc (fun _=>contDiffOn_const) (fun n=>(U n).2.2.1)
    K Ko N (max M Mb) (zero_le_one.trans (M₀.trans (le_max_left _ _))) bd p y Y ky 0 v
    ⟨square s.val s.property p y Y VY,(C s.val s.property).actualTimelike p y Y,hand z v⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_two_closed_physical_estimates_give_a_true_native_observer_room_across_every_original_join_without_an_open_rim_price