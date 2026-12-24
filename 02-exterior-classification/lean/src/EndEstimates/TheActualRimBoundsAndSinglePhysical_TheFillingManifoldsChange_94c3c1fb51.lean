import C30RTod6TheSingleActualPhysicalReferenceHeightOnAnOriginalCompactPaysTheMovingWeightedRoomOnEveryDifferentTrueFillingAtTheSolvedGraphsOwnHeight
import C30RTod6TheActualNativeRegisteredAngleOfEveryDifferentRetainedFillingIsThePhysicalMovingNormalAngleOfTheSameOriginalGraphAndSingleReferenceClock
import C30RSeatSpin.OriginalPhysicalTheSameCofinalFillingChartsPayOneWeightedAngleAcrossTheOriginalCompactCoreR2
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

/-- Literal simultaneous reads of the unchanged open original page in two
actual equidimensional spatial charts, and its original 4-metric at all times. -/
def C30RTod6OneTrueUnchangedChartOfThisMovingFilling {X B:Type*}[TopologicalSpace X][TopologicalSpace B]
    (A:ActualSpatialMetricAtlas B)(F:C30RTod5ActualSameFillingSharpFamily A)(s:ℝ)
    (P:OpenPartialHomeomorph X B)(V:Set X)(E:OpenPartialHomeomorph X SpaceModel)(k:B)(G:Cov2):Prop:=
  ∀x∈V,x∈E.source→P x∈(A.chart k).source ∧ A.chart k (P x)=E x ∧
       ∀t:ℝ,(F.nativeSharp s).metricAt 0 k (actualAxisRepack.symm (t,E x))=G (actualAxisRepack.symm (t,E x))

/-- The angle is evaluated entirely on the original spacetime chart,
at the solved graph's own height and for the true original clock. -/
def c30rTod6MovingOriginalGraphAndFixedClockAngle {X:Type*}[TopologicalSpace X]
    (E:OpenPartialHomeomorph X SpaceModel)(G:Cov2)(u w:X→ℝ)(q:X)(c:ℝ):ℝ:=
  let z:=actualAxisRepack.symm (u q,E q);
  -chartB G z (stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope (u∘E.symm)) z)
    (graphActualTemporalObserver G (c30rTod5TrueComparisonClock (w∘E.symm) c) z)

/-- The interior needs only actual original derivative reserves and the
consistent co-orientation, and the edge needs only actual original normal
angles. Both may use different genuine receiving charts. The same reference
works for every n; no continuity across incomparable compactifications or
bounded angle in their interiors is a hypothesis. The conclusion holds in
*every* original chart which reads that same point, not just the maximum's chart. -/
theorem c30rTod6_the_original_edge_angles_and_one_original_weighted_clock_bound_all_the_actual_moving_graph_angles_on_the_whole_compact_even_when_its_filled_manifold_changes
    {X:Type*}[TopologicalSpace X][ChartedSpace SpaceModel X][IsManifold CutModel ∞ X]
    (B:ℕ→Type*)[∀n,TopologicalSpace (B n)][∀n,T2Space (B n)][∀n,CompactSpace (B n)]
    [∀n,PreconnectedSpace (B n)][∀n,Nonempty (B n)]
    [∀n,ChartedSpace SpaceModel (B n)][∀n,IsManifold CutModel ∞ (B n)]
    (A:∀n,ActualSpatialMetricAtlas (B n))(F:∀n,C30RTod5ActualSameFillingSharpFamily (A n))
    (s:ℕ→ℝ)(T:∀n,C30RTod5PhysicalFutureAffineColumn (A n) (F n) (s n))
    (e:∀n,OpenPartialHomeomorph X (B n))(pi:∀n,ContMDiffOn CutModel CutModel ∞ (e n).symm (e n).target)
    (K V:Set X)(kc:IsCompact K)(vo:IsOpen V)(kv:K⊆V)(ve:∀n,V⊆(e n).source)
    (w:X→ℝ)(ws:ContMDiffOn CutModel RModel ∞ w V)
    (ac:∀n p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ ((A n).chart p).symm ((A n).chart p).target)
    (u:∀n,B n→ᵇℝ)(uc:∀n p,ContDiffOn ℝ ∞ (u n∘((A n).chart p).symm) ((A n).chart p).target)
    (pos:∀n,((F n).nativeSharp (s n)).pressureAdmissible 0 (u n))
    (eqn:∀n,actualFillingCompactADMPhysicalResidual (A n) ((F n).nativeSharp (s n)) 0 (u n)=0)
    (lor:∀n p y,y∈((A n).chart p).target→∃J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀a b,actualFillingPair4 ((F n).G (s n) p y) a b=graphMinkowskiPair (J a) (J b))
    (initial:∀n,∃p:B n,let y:=(A n).chart p p;let G:=((F n).nativeSharp (s n)).metricAt 0 p
      let z:=actualFillingNativeADMRead p y;let W:=actualAxisRepack.symm ((1:ℝ),(T n).v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0)
    (c a b C L H rim:ℝ)(ap:0≤a)(bp:0≤b)(cp:0≤C)(lp:0<L)(hp:1≤H)(rp:1≤rim)
    (heights:∀n q,q∈K→u n (e n q)-w q+c∈Icc 1 H)
    (rooms:∀ n q,q∈K→∃(E:OpenPartialHomeomorph X SpaceModel)(k:B n)(G:Cov2),
      q∈E.source ∧ C30RTod6OneTrueUnchangedChartOfThisMovingFilling (A n) (F n) (s n) (e n) V E k G ∧
      let θ:=c30rTod5TrueComparisonClock (w∘E.symm) c
      0<fderiv ℝ θ (actualFillingNativeADMRead k (E q)) (actualAxisRepack.symm (1,(T n).v k (E q))) ∧
      C30RLead14OriginalWeightedReserve G θ (actualAxisRepack.symm (u n (e n q),E q)) a b C L)
    (boundary:∀ n q,q∈K \ interior K→∃(E:OpenPartialHomeomorph X SpaceModel)(k:B n)(G:Cov2),
      q∈E.source ∧ C30RTod6OneTrueUnchangedChartOfThisMovingFilling (A n) (F n) (s n) (e n) V E k G ∧
      c30rTod6MovingOriginalGraphAndFixedClockAngle E G (fun x=>u n (e n x)) w q c≤rim):
    ∃m≥1,∀n q,q∈K→∀(E:OpenPartialHomeomorph X SpaceModel)(k:B n)(G:Cov2),
      q∈E.source→C30RTod6OneTrueUnchangedChartOfThisMovingFilling (A n) (F n) (s n) (e n) V E k G→
      c30rTod6MovingOriginalGraphAndFixedClockAngle E G (fun x=>u n (e n x)) w q c∈Icc 1 m:=by
  classical
  have takePad(n:ℕ):=c30rTod6_the_one_true_original_reference_germ_on_a_compact_pays_each_different_filling_its_genuine_registered_moving_weight_room_at_the_actual_height
    (A n) (F n) (s n) (T n) (e n) (pi n) K V kc vo kv (ve n) w ws (ac n) (u n)
    (fun p=>(uc n p).of_le (by simp)) (pos n)
  choose pad pc near weight using takePad
  have padAt(n:ℕ)(q:X)(h:q∈K):pad n (e n q)=w q:=
    (near n q h).self_of_nhds.trans (congrArg w ((e n).left_inv (ve n (kv h))))
  have sc(n:ℕ)(p:B n):ContDiffOn ℝ ∞ (pad n∘((A n).chart p).symm) ((A n).chart p).target:=
    contMDiffOn_iff_contDiffOn.mp ((pc n).comp_contMDiffOn (ac n p))
  let R:=(fun n=>((F n).nativeSharp (s n)).registerSameHeight 0 (u n) (fun p=>(uc n p).of_le (by simp)) (pos n))
  let val:=(fun n (p:B n)=>(R n).writtenFixedComparisonAngle (pad n) p ((A n).chart p p))
  have actual(n:ℕ)(q:X)(qK:q∈K)(E:OpenPartialHomeomorph X SpaceModel)(k:B n)(G:Cov2)
      (qe:q∈E.source)(same:C30RTod6OneTrueUnchangedChartOfThisMovingFilling (A n) (F n) (s n) (e n) V E k G):
      val n (e n q)=c30rTod6MovingOriginalGraphAndFixedClockAngle E G (fun x=>u n (e n x)) w q c:=
    c30rTod6_the_same_registered_comparison_angle_on_each_different_filling_is_the_literal_angle_of_its_moving_original_graph_against_one_true_reference_clock
      (A n) (F n) (s n) (e n) E V vo (ve n) q (kv qK) qe k G (u n) (pad n) w
      (fun p=>(uc n p).of_le (by simp)) (fun p=>(sc n p).of_le (by simp)) (pos n) (near n q qK) same c
  have paid(n:ℕ)(q:X)(h:q∈K):C30RTod2SameActualCofinalWeightedReceivingRoom (A n) (F n) (s n)
      (T n) (u n) (pad n) c a b C L (e n q):=by
    obtain ⟨E,k,G,qe,read,sg,pr⟩:=rooms n q h
    exact weight n q h E k qe G read c a b C L sg pr
  let cost:=c30rLead14OriginalWeightedConstant a b C L*(H^2+H)
  let den:=(3/32:ℝ)*(L^((1/2):ℝ))^2
  let β:=8+(cost+1)/den
  have dp:0<den:=mul_pos (by norm_num) (sq_pos_of_pos (Real.rpow_pos_of_pos lp _))
  have co:0≤cost:=mul_nonneg (c30rLead14_original_graph_universal_weight_constant_nonnegative a b C L ap bp cp lp)
    (add_nonneg (sq_nonneg _) (zero_le_one.trans hp))
  have β₈:8≤β:=le_add_of_nonneg_right (div_nonneg (add_nonneg co zero_le_one) dp.le)
  have consume:cost<(3/32:ℝ)*β*(L^((1/2):ℝ))^2:=by
    have eq:den*β=den*8+cost+1:=by dsimp only [β];field_simp [dp.ne'] <;> ring
    rw [show (3/32:ℝ)*β*(L^((1/2):ℝ))^2=den*β by dsimp only [den];ring,eq]
    linarith only [dp]
  have whole:=c30rTod2_paid_original_receiving_rooms_bound_the_actual_registered_cofinal_angles_on_the_same_compact_orbit_core
    B A F s T e K kc (fun n=>kv.trans (ve n)) u pad (fun n=>(pc n).continuous) uc sc pos eqn lor initial
    c a b C L H β rim ap bp cp lp β₈ rp consume paid
  have hi(n:ℕ)(q:X)(qK:q∈K):u n (e n q)-pad n (e n q)+c∈Icc 1 H:=by rw [padAt n q qK];exact heights n q qK
  have br(n:ℕ)(q:X)(hq:q∈K \ interior K):val n (e n q)≤rim:=by
    obtain ⟨E,k,G,h,read,ab⟩:=boundary n q hq
    exact (actual n q hq.1 E k G h read).trans_le ab
  have max1:1≤Real.exp (Real.log (max 2 rim)+β*Real.log H):=by
    apply Real.one_le_exp
    exact add_nonneg (Real.log_nonneg (rp.trans (le_max_right _ _)))
      (mul_nonneg ((show (0:ℝ)≤8 by norm_num).trans β₈) (Real.log_nonneg hp))
  refine ⟨_,max1,?_⟩
  intro n q h E k G qe read
  rw [←actual n q h E k G qe read]
  exact whole hi br n q h
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_original_edge_angles_and_one_original_weighted_clock_bound_all_the_actual_moving_graph_angles_on_the_whole_compact_even_when_its_filled_manifold_changes
