import C30RSeatSpin.OriginalPhysicalTheTrueCoreAngleUsesTheFiniteReceivingRoomsThatActuallyPayItsFixedClockReserve
import C30RSeatSpin.OriginalPhysicalTheSameTrueCofinalRetainedPagesCarryTheirOwnWeightedAnglesOnOneOriginalCompactCoreR4

/-! Over different cofinal fills the genuine compact maximum lies
on the same original core. A point of it uses whichever one
registered receiving room pays the clock reserve; it need not use
the chart centered at that point, and no angle is independently
assumed continuous across different fillings. -/

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

/-- The physical contents that must be paid by one actual chart
over an original compact core point. -/
def C30RTod2SameActualCofinalWeightedReceivingRoom
    {B : Type*} [TopologicalSpace B] (A : ActualSpatialMetricAtlas B)
    (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (T : C30RTod5PhysicalFutureAffineColumn A F s)
    (u w : B→ℝ) (c a b C L : ℝ) (x : B) : Prop :=
  ∃ (p : B) (y : SpaceModel) (O : Set SpaceModel),IsOpen O ∧ y∈O ∧
    O⊆(A.chart p).target ∧ (A.chart p).symm y=x ∧
    let G := (F.nativeSharp s).metricAt 0 p
    let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c
    let z₀ := actualFillingNativeADMRead p y
    let h := u∘(A.chart p).symm
    (∀ z,(actualAxisRepack z).2∈O→0<graphActualClockSquare G θ z) ∧
    0<fderiv ℝ θ z₀ (actualAxisRepack.symm (1,T.v p y)) ∧
    C30RLead14OriginalWeightedReserve G θ (actualGraphTiltedRepackImmersion h y) a b C L

/-- The actual measured angle is continuous and future oriented at
the compact core point and has its own weighted maximum chart.
All three facts use the same native solved graph and same reference. -/
theorem c30rTod2_one_actual_physical_weight_room_pays_the_registered_angle_sign_continuity_and_its_maximum_chart
    {B : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B] [PreconnectedSpace B] [Nonempty B]
    [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (T : C30RTod5PhysicalFutureAffineColumn A F s)
    (u : B→ᵇℝ) (w : B→ℝ)
    (UC : ∀ p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target)
    (WC : ∀ p,ContDiffOn ℝ ∞ (w∘(A.chart p).symm) (A.chart p).target)
    (P : (F.nativeSharp s).pressureAdmissible 0 u)
    (Z : actualFillingCompactADMPhysicalResidual A (F.nativeSharp s) 0 u=0)
    (Lor : ∀ p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (F.G s p y) a b=graphMinkowskiPair (J a) (J b))
    (initial : ∃ p : B,
      let y := A.chart p p
      let G := (F.nativeSharp s).metricAt 0 p
      let z := actualFillingNativeADMRead p y
      let W := actualAxisRepack.symm ((1:ℝ),T.v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0)
    (c a b C L : ℝ) (x : B)
    (paid : C30RTod2SameActualCofinalWeightedReceivingRoom A F s T u w c a b C L x) :
    let R := (F.nativeSharp s).registerSameHeight 0 u (fun j=>(UC j).of_le (by simp)) P
    let v := fun q=>R.writtenFixedComparisonAngle w q (A.chart q q)
    1≤v x ∧ ContinuousAt v x ∧
      Nonempty (C30RLead14OriginalWeightChart (fun q=>u q-w q+c) v x a b C L) := by
  intro R v
  obtain ⟨p,y,O,Oo,yO,OT,readx,time,hand,price⟩ := paid
  have Y := OT yO
  let G := (F.nativeSharp s).metricAt 0 p
  let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c
  let z := actualFillingNativeADMRead p y
  have zy : (actualAxisRepack z).2=y := by
    simp only [z,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
  have tp : 0<graphActualClockSquare G θ z := time z (zy.symm ▸ yO)
  have A₁ : 1≤v ((A.chart p).symm y) :=
    c30rTod5_the_true_physical_future_column_orients_the_registered_comparison_angle_without_an_outer_angle_input
      A F s T u w (fun q=>(UC q).of_le (by simp)) (fun q=>(WC q).of_le (by simp)) P Lor initial p y Y c tp hand
  have reading (q : B) (y : SpaceModel) (_ : y∈(A.chart q).target) :
      (actualAxisRepack (R.read q y)).2=y := by
    change (actualAxisRepack (actualFillingNativeADMRead q y)).2=y
    simp only [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
  have sym (q : B) (y : SpaceModel) (Y : y∈(A.chart q).target) :
      (R.G q (R.read q y)).transpose=R.G q (R.read q y) := by
    change (((F.nativeSharp s).metricAt 0 q (actualFillingNativeADMRead q y))).transpose=
      (F.nativeSharp s).metricAt 0 q (actualFillingNativeADMRead q y)
    rw [F.nativeSharpReadsAllOriginalMetricSlots]; exact F.symmetric s q y Y
  obtain ⟨_,vc,views⟩ := R.the_same_fixed_height_owns_one_continuous_physical_angle_on_the_retained_piece
    w reading (fun q=>(WC q).of_le (by simp)) sym
  have ep := (views p y Y c).1
  change R.writtenFixedComparisonPressure w ((A.chart p).symm y)
    (A.chart ((A.chart p).symm y) ((A.chart p).symm y))=graphActualClockSquare G θ z at ep
  have cp : 0<R.writtenFixedComparisonPressure w ((A.chart p).symm y)
    (A.chart ((A.chart p).symm y) ((A.chart p).symm y)) := by rw [ep]; exact tp
  have cv : ContinuousAt v ((A.chart p).symm y) := vc _ cp
  have chart :=
    c30rTod5_the_same_filled_sharp_graph_and_its_actual_buffered_comparison_clock_produce_its_own_retained_weight_chart
      A F s u w UC WC P Z p y O Oo yO OT (fun q Q=>Lor p q (OT Q)) c a b C L time price
      (zero_lt_one.trans_le A₁)
  exact readx ▸ ⟨A₁,cv,chart⟩

/-- Genuine actual chart prices give a single weighted-angle bound
on the original compact core, even though the solved stationary
manifolds and their compact domains vary with the cofinal index.
No array of interior angle values or interior slope bounds is
an input. The only boundary angles are those of the same graph
against the chosen, retained physical reference height. -/
theorem c30rTod2_paid_original_receiving_rooms_bound_the_actual_registered_cofinal_angles_on_the_same_compact_orbit_core
    {X : Type*} [TopologicalSpace X]
    (B : ℕ→Type*) [∀ n,TopologicalSpace (B n)] [∀ n,T2Space (B n)]
    [∀ n,CompactSpace (B n)] [∀ n,PreconnectedSpace (B n)] [∀ n,Nonempty (B n)]
    [∀ n,ChartedSpace SpaceModel (B n)] [∀ n,IsManifold CutModel ∞ (B n)]
    (A : ∀ n,ActualSpatialMetricAtlas (B n)) (F : ∀ n,C30RTod5ActualSameFillingSharpFamily (A n))
    (s : ℕ→ℝ) (T : ∀ n,C30RTod5PhysicalFutureAffineColumn (A n) (F n) (s n))
    (e : ∀ n,OpenPartialHomeomorph X (B n))
    (K : Set X) (Kc : IsCompact K) (Ke : ∀ n,K⊆(e n).source)
    (u : ∀ n,B n→ᵇℝ) (w : ∀ n,B n→ℝ) (wc : ∀ n,Continuous (w n))
    (UC : ∀ n p,ContDiffOn ℝ ∞ (u n∘((A n).chart p).symm) ((A n).chart p).target)
    (WC : ∀ n p,ContDiffOn ℝ ∞ (w n∘((A n).chart p).symm) ((A n).chart p).target)
    (P : ∀ n,((F n).nativeSharp (s n)).pressureAdmissible 0 (u n))
    (Z : ∀ n,actualFillingCompactADMPhysicalResidual (A n) ((F n).nativeSharp (s n)) 0 (u n)=0)
    (Lor : ∀ n p y,y∈((A n).chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 ((F n).G (s n) p y) a b=graphMinkowskiPair (J a) (J b))
    (initial : ∀ n,∃ p : B n,
      let y := (A n).chart p p
      let G := ((F n).nativeSharp (s n)).metricAt 0 p
      let z := actualFillingNativeADMRead p y
      let W := actualAxisRepack.symm ((1:ℝ),(T n).v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0)
    (c a b C L H β rim : ℝ) (a₀ : 0≤a) (b₀ : 0≤b) (C₀ : 0≤C) (L₀ : 0<L)
    (β₈ : 8≤β) (rim1 : 1≤rim)
    (betaPrice : c30rLead14OriginalWeightedConstant a b C L*(H^2+H)<(3/32)*β*(L^((1/2):ℝ))^2)
    (paid : ∀ n x,x∈K→C30RTod2SameActualCofinalWeightedReceivingRoom (A n) (F n) (s n) (T n)
      (u n) (w n) c a b C L (e n x)) :
    let R := fun n=>((F n).nativeSharp (s n)).registerSameHeight 0 (u n) (fun j=>(UC n j).of_le (by simp)) (P n)
    let f := fun n (x : B n)=>u n x-w n x+c
    let v := fun n (x : B n)=>(R n).writtenFixedComparisonAngle (w n) x ((A n).chart x x)
    (∀ n x,x∈K→f n (e n x)∈Icc 1 H) →
    (∀ n x,x∈K \ interior K→v n (e n x)≤rim) →
    ∀ n x,x∈K→v n (e n x)∈Icc 1 (Real.exp (Real.log (max 2 rim)+β*Real.log H)) := by
  intro R f v heights edge
  have data (n : ℕ) (x : X) (X₀ : x∈K) :
      1≤v n (e n x) ∧ ContinuousAt (v n) (e n x) ∧
      Nonempty (C30RLead14OriginalWeightChart (f n) (v n) (e n x) a b C L) :=
    c30rTod2_one_actual_physical_weight_room_pays_the_registered_angle_sign_continuity_and_its_maximum_chart
      (A n) (F n) (s n) (T n) (u n) (w n) (UC n) (WC n) (P n) (Z n) (Lor n) (initial n)
      c a b C L (e n x) (paid n x X₀)
  let e' := fun n=>(e n).symm
  have cf (n : ℕ) : ContinuousOn (f n∘e n) K :=
    (((u n).continuous.sub (wc n)).add continuous_const).comp_continuousOn
      ((e n).continuousOn.mono (Ke n))
  have cv (n : ℕ) : ContinuousOn (v n∘e n) K := by
    intro x X₀
    exact ((data n x X₀).2.1.comp ((e n).continuousOn.continuousAt ((e n).open_source.mem_nhds (Ke n X₀)))).continuousWithinAt
  have eqf (n : ℕ) : EqOn ((f n∘e n)∘e' n) (f n) (e' n).source :=
    fun x Y=>congrArg (f n) ((e n).right_inv Y)
  have eqv (n : ℕ) : EqOn ((v n∘e n)∘e' n) (v n) (e' n).source :=
    fun x Y=>congrArg (v n) ((e n).right_inv Y)
  refine c30rTod2_actual_later_filled_pages_bound_all_original_core_angles_with_one_shared_native_weight_price
    B e' K Kc (fun n=>f n∘e n) (fun n=>v n∘e n) f v cf cv eqf eqv a b C L H β rim
    a₀ b₀ C₀ L₀ β₈ rim1 betaPrice heights (fun n x X₀=>(data n x X₀).1) edge ?_
  intro n x X₀
  have K₀ := interior_subset X₀
  exact ⟨e n x,(e n).map_source (Ke n K₀),(e n).left_inv (Ke n K₀),(data n x K₀).2.2⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_one_actual_physical_weight_room_pays_the_registered_angle_sign_continuity_and_its_maximum_chart
#print axioms EMClassification.Tod4.c30rTod2_paid_original_receiving_rooms_bound_the_actual_registered_cofinal_angles_on_the_same_compact_orbit_core
