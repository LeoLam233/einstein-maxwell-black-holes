import C30RTod5EveryActualSharpGraphInOneTrueBufferedRoomPaysItsPhysicalRetainedWeightChartR4
import C30RTod5TheActualSharpsOwnOrientedClockGivesThePositiveIntrinsicComparisonAngleR4
import C30RTod5TheRetainedPhysicalWeightUsesItsActualMaximalNormalCharts

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section

private theorem actualWeightChart_uses_same_angle_on_an_open_part_of_its_reader
    {B : Type*} [TopologicalSpace B] {σ v v' : B→ℝ} {p : B} {a b C L : ℝ}
    (R : C30RLead14OriginalWeightChart σ v p a b C L) (V : Set B)
    (Vo : IsOpen V) (P : p∈V) (same : EqOn v' v V) :
    Nonempty (C30RLead14OriginalWeightChart σ v' p a b C L) := by
  let E := R.U∩R.chart ⁻¹' V
  have vp : R.chart R.x∈V := R.atPoint.symm ▸ P
  have Vn : R.chart ⁻¹' V∈𝓝 R.x := R.continuous (Vo.mem_nhds vp)
  have N : E∈𝓝 R.x := Filter.inter_mem (R.Uo.mem_nhds R.xU) Vn
  obtain ⟨U,H,O,X⟩ := mem_nhds_iff.mp N
  have sub : U⊆R.U := fun y Y=>(H Y).1
  exact ⟨{
    U := U
    Uo := O
    x := R.x
    xU := X
    chart := R.chart
    atPoint := R.atPoint
    continuous := R.continuous
    G := R.G
    σ := R.σ
    j := R.j
    n := R.n
    W := R.W
    Wo := R.Wo
    jW := fun y Y=>R.jW (sub Y)
    smoothG := R.smoothG
    smoothBil := R.smoothBil
    nondet := R.nondet
    smoothClock := R.smoothClock
    isTemporal := R.isTemporal
    jSmooth := R.jSmooth.mono sub
    nSmooth := R.nSmooth.mono sub
    hPositive := R.hPositive
    hNondet := fun y Y=>R.hNondet y (sub Y)
    metricNear := R.metricNear
    geom := fun y Y=>R.geom y (sub Y)
    frame := R.frame
    lorentz := R.lorentz
    symm := R.symm
    future := R.future
    reserve := R.reserve
    clock := R.clock.mono sub
    angle := fun y Y=>(same (H Y).2).trans (R.angle (sub Y)) }⟩

/-- The actual fixed sharp graph, measured on a true compact part
of its original physical filling, obtains the interior comparison
angle bound from that same graph's controlled boundary angle and
one physical temporal-clock reserve. No interior angle or
geometric maximal immersion is a separate input. Outside the
true part the auxiliary scalar is clipped only for the weighted
maximum argument; on the measured part it is unchanged. -/
theorem c30rTod5_the_actual_sharp_maximal_graph_uses_its_own_rim_and_a_fixed_receiving_atlas_to_pay_its_interior_measured_angle
    {B : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B] [PreconnectedSpace B] [Nonempty B]
    [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (C : C30RTod5PhysicalFutureAffineColumn A F s)
    (u : B→ᵇℝ) (w : B→ℝ) (wC : Continuous w)
    (UC : ∀ p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target)
    (WC : ∀ p,ContDiffOn ℝ ∞ (w∘(A.chart p).symm) (A.chart p).target)
    (P : (F.nativeSharp s).pressureAdmissible 0 u)
    (Z : actualFillingCompactADMPhysicalResidual A (F.nativeSharp s) 0 u=0)
    (Lor : ∀ p y,y∈(A.chart p).target→∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (F.G s p y) a b=graphMinkowskiPair (L a) (L b))
    (initial : ∃ p : B,
      let y := A.chart p p
      let G := (F.nativeSharp s).metricAt 0 p
      let z := actualFillingNativeADMRead p y
      let W := actualAxisRepack.symm ((1:ℝ),C.v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0)
    (K V : Set B) (Kc : IsCompact K) (Vo : IsOpen V) (KV : K⊆V)
    (c a b E L B₀ β ε rim : ℝ) (a0 : 0≤a) (b0 : 0≤b) (E0 : 0≤E)
    (L0 : 0<L) (β8 : 8≤β) (ε0 : 0<ε) (rim1 : 1≤rim)
    (fixed : c30rLead14OriginalWeightedConstant a b E L*(B₀^2+B₀)<
      (3/32)*β*(L^((1/2):ℝ))^2)
    (time : ∀ p z,(actualAxisRepack z).2∈(A.chart p).target→
      (A.chart p).symm (actualAxisRepack z).2∈V→
      let G := (F.nativeSharp s).metricAt 0 p
      let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c
      0<graphActualClockSquare G θ z ∧
        0<fderiv ℝ θ z (actualAxisRepack.symm (1,C.v p (actualAxisRepack z).2))) :
    let R := (F.nativeSharp s).registerSameHeight 0 u (fun j=>(UC j).of_le (by simp)) P
    let v := fun p=>R.writtenFixedComparisonAngle w p (A.chart p p)
    let σ := fun p=>u p-w p+c
    (∀ p∈K,σ p≤B₀) →
    (∀ p∈K\interior K,0<σ p→v p≤rim) →
    (∀ x∈interior K,∃p,x∈(A.chart p).source ∧
      let y := A.chart p x
      let G := (F.nativeSharp s).metricAt 0 p
      let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c
      let h := (u:B→ℝ)∘(A.chart p).symm
      C30RLead14OriginalWeightedReserve G θ (actualGraphTiltedRepackImmersion h y) a b E L) →
    ∀ p∈K,ε≤σ p→v p∈Icc 1 (Real.exp (Real.log (max 2 rim)+β*(Real.log B₀-Real.log ε))) := by
  intro R v σ top boundary ambient
  let clip := fun p=>max 1 (v p)
  have σC : Continuous σ := (u.continuous.sub wC).add continuous_const
  have UC₂ (p : B) := (UC p).of_le (show (2:ℕ∞ω)≤∞ by simp)
  have WC₂ (p : B) := (WC p).of_le (show (2:ℕ∞ω)≤∞ by simp)
  have plus (p : B) (PV : p∈V) : 1≤v p := by
    let y := A.chart p p
    let z := actualFillingNativeADMRead p y
    have Y : y∈(A.chart p).target := (A.chart p).map_source (A.memSource p)
    have id : (A.chart p).symm y=p := (A.chart p).left_inv (A.memSource p)
    have row : (actualAxisRepack z).2=y := by
      simp only [z,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
    have T := time p z (row.symm ▸ Y) (by rw [row,id]; exact PV)
    change 0<graphActualClockSquare ((F.nativeSharp s).metricAt 0 p)
      (c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c) z ∧
      0<fderiv ℝ (c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c) z
        (actualAxisRepack.symm (1,C.v p (actualAxisRepack z).2)) at T
    rw [row] at T
    have M := c30rTod5_the_true_physical_future_column_orients_the_registered_comparison_angle_without_an_outer_angle_input
      A F s C u w UC₂ WC₂ P Lor initial p y Y c T.1 T.2
    change 1≤v ((A.chart p).symm y) at M
    rwa [id] at M
  have read (p : B) (y : SpaceModel) (_ : y∈(A.chart p).target) :
      (actualAxisRepack (R.read p y)).2=y := by
    change (actualAxisRepack (actualFillingNativeADMRead p y)).2=y
    simp only [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
  have sym (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      (R.G p (R.read p y)).transpose=R.G p (R.read p y) := by
    change (((F.nativeSharp s).metricAt 0 p (actualFillingNativeADMRead p y))).transpose=
      (F.nativeSharp s).metricAt 0 p (actualFillingNativeADMRead p y)
    rw [F.nativeSharpReadsAllOriginalMetricSlots]; exact F.symmetric s p y Y
  obtain ⟨_,vct,_⟩ := R.the_same_fixed_height_owns_one_continuous_physical_angle_on_the_retained_piece w read WC₂ sym
  have vC : ContinuousOn v K := by
    intro p PK
    let y := A.chart p p
    let z := actualFillingNativeADMRead p y
    let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c
    let G := (F.nativeSharp s).metricAt 0 p
    have Y : y∈(A.chart p).target := (A.chart p).map_source (A.memSource p)
    have id : (A.chart p).symm y=p := (A.chart p).left_inv (A.memSource p)
    have row : (actualAxisRepack z).2=y := read p y Y
    have temp : 0<graphActualClockSquare G θ z :=
      (time p z (row.symm ▸ Y) (by rw [row,id]; exact KV PK)).1
    have dw := ((WC p).contDiffAt ((A.chart p).open_target.mem_nhds Y)).differentiableAt (by simp)
    have D := c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height
      (w∘(A.chart p).symm) c z (by rwa [row])
    have E₀ : graphActualClockCovector θ z =
        actualFillingTimeGraphConormal (actualFillingNativeGraphSlope A w p z) := D
    have Q : graphActualClockSquare G θ z=R.writtenFixedComparisonPressure w p y := by
      unfold graphActualClockSquare graphActualClockGradient
      rw [E₀]
      rfl
    have price : 0<R.writtenFixedComparisonPressure w p y := by rw [←Q]; exact temp
    exact ((vct p) price).continuousWithinAt
  have maxC : Continuous (fun x : ℝ=>max 1 x) := continuous_const.max continuous_id
  have clipC : ContinuousOn clip K := maxC.comp_continuousOn vC
  have equal : EqOn clip v V := fun p PV=>max_eq_right (plus p PV)
  have rims (p : B) (Y : p∈K\interior K) (q : 0<σ p) : clip p≤rim := by
    rw [equal (KV Y.1)]; exact boundary p Y q
  have charts (x : B) (xK : x∈interior K) (_ : 0<σ x) :
      Nonempty (C30RLead14OriginalWeightChart σ clip x a b E L) := by
    obtain ⟨p,xp,ambient'⟩:=ambient x xK
    let ep := A.chart p
    let O := ep.target∩ep.symm ⁻¹' V
    let y := ep x
    have id : ep.symm y=x := ep.left_inv xp
    have pV : x∈V := KV (interior_subset xK)
    have Oo : IsOpen O := ep.continuousOn_symm.isOpen_inter_preimage ep.open_target Vo
    have Y : y∈O := ⟨ep.map_source xp,by rw [mem_preimage,id]; exact pV⟩
    have T (z : SpaceTimeModel) (Z : (actualAxisRepack z).2∈O) :
        0<graphActualClockSquare ((F.nativeSharp s).metricAt 0 p)
          (c30rTod5TrueComparisonClock (w∘ep.symm) c) z := (time p z Z.1 Z.2).1
    have a₀ : 0<v (ep.symm y) := by rw [id]; exact zero_lt_one.trans_le (plus x pV)
    obtain ⟨J⟩ := c30rTod5_the_same_filled_sharp_graph_and_its_actual_buffered_comparison_clock_produce_its_own_retained_weight_chart
      A F s u w UC WC P Z p y O Oo Y inter_subset_left (fun r Q=>Lor p r Q.1) c a b E L T ambient' a₀
    have J' : C30RLead14OriginalWeightChart σ v x a b E L := id ▸ J
    exact actualWeightChart_uses_same_angle_on_an_open_part_of_its_reader J' V Vo pV equal
  intro p PK hε
  have bnd := c30rTod5_the_true_maximal_section_reuses_its_own_physical_boundary_angle_on_any_retained_compact_piece
    K Kc σ clip σC clipC a b E L B₀ β ε rim a0 b0 E0 L0 β8 ε0 rim1 fixed top (fun x=>le_max_left _ _)
    rims charts p PK hε
  exact ⟨plus p (KV PK),(le_max_right _ _).trans bnd⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_sharp_maximal_graph_uses_its_own_rim_and_a_fixed_receiving_atlas_to_pay_its_interior_measured_angle
