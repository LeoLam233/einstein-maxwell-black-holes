import C30RSeatSpin.OriginalPhysicalTheTrueCoreAngleUsesTheFiniteReceivingRoomsThatActuallyPayItsFixedClockReserve
import C30RTod5TheSameFixedComparisonPaysAUniformReserveOnItsActualFiniteSharpCoreAtlasR4

/-! On one true compact physical piece the weight coefficient and
angle bound are chosen using only the retained metric, fixed clock,
height tube and rim. They do not vary with the positive graph. The
same argument works in the true core and on an installed join where
the physical time coordinate itself is temporal. -/

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction BigOperators
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B] [Nonempty B] [PreconnectedSpace B]
  [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]

private theorem c30rTod2_true_stationary_comparison_clock_has_the_same_covector_and_pressure_at_every_height
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (p : B) (w : SpaceModel→ℝ) (c : ℝ) (z Z : SpaceTimeModel)
    (zy : (actualAxisRepack z).2=(actualAxisRepack Z).2)
    (dw : DifferentiableAt ℝ w (actualAxisRepack z).2) :
    let G := (F.nativeSharp s).metricAt 0 p
    let θ := c30rTod5TrueComparisonClock w c
    fderiv ℝ θ z=fderiv ℝ θ Z ∧ graphActualClockSquare G θ z=graphActualClockSquare G θ Z := by
  intro G θ
  have g : G z=G Z := by
    simp only [G,ActualFillingNativeADMAtlas.metricAt,zy]
  have dw' : DifferentiableAt ℝ w (actualAxisRepack Z).2 := zy ▸ dw
  have cov : graphActualClockCovector θ z=graphActualClockCovector θ Z := by
    have a := c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height w c z dw
    have b := c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height w c Z dw'
    change graphActualClockCovector θ z =
      actualFillingTimeGraphConormal (fun i=>fderiv ℝ w (actualAxisRepack z).2 (endUnitAxis i)) at a
    change graphActualClockCovector θ Z =
      actualFillingTimeGraphConormal (fun i=>fderiv ℝ w (actualAxisRepack Z).2 (endUnitAxis i)) at b
    exact a.trans ((congrArg (fun y : SpaceModel=>
      actualFillingTimeGraphConormal (fun i=>fderiv ℝ w y (endUnitAxis i))) zy).trans b.symm)
  refine ⟨?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    rw [←sum_smul_eAxis v]
    simp only [map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _=>congrArg (fun t : ℝ=>v i*t) (congrFun cov i))
  · unfold graphActualClockSquare graphActualClockGradient
    rw [g,cov]

/-- The genuine finite receiving rooms give one angle bound for every
actual later sharp graph in the compact parameter band. Its hypotheses
are a single physical comparison clock, open measured tensor charts,
its height interval, and the graph's own rim bound. No independent
choice of a weight value, interior reserve, angle or ambient observer
is made for the different graphs. -/
theorem c30rTod2_one_genuine_compact_clock_and_its_actual_finite_ambient_readers_pay_uniform_core_or_join_angles_for_the_same_positive_maximal_graphs
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (J : Set ℝ) (Jc : IsCompact J) (K : Set B) (Kc : IsCompact K)
    (V : Set B) (Vo : IsOpen V) (KV : K⊆V)
    (w : B→ℝ) (wC : Continuous w)
    (WC : ∀ p,ContDiffOn ℝ ∞ (w∘(A.chart p).symm) (A.chart p).target)
    (lo hi rim : ℝ) (hh : lo≤hi) (rim1 : 1≤rim) (wH : ∀ x∈K,w x∈Icc lo hi)
    (O : B→Set (ℝ×SpaceTimeModel)) (Oo : ∀ p,IsOpen (O p))
    (contains : ∀ p s y,s∈J→y∈(A.chart p).target→(A.chart p).symm y∈V→
      ∀ t∈Icc lo hi,(s,actualAxisRepack.symm (t,y))∈O p)
    (chart : ∀ p z,z∈O p→(actualAxisRepack z.2).2∈(A.chart p).target)
    (GS : ∀ p a b,ContDiffOn ℝ ∞
      (fun z : ℝ×SpaceTimeModel=>(F.nativeSharp z.1).metricAt 0 p z.2 a b) (O p))
    (det : ∀ p z,z∈O p→IsUnit ((F.nativeSharp z.1).metricAt 0 p z.2).det)
    (temp : ∀ p z,z∈O p→0<graphActualClockSquare
      ((F.nativeSharp z.1).metricAt 0 p)
      (c30rTod5TrueComparisonClock (w∘(A.chart p).symm) (1+(hi-lo))) z.2)
    (C : ∀ s∈J,C30RTod5PhysicalFutureAffineColumn A F s)
    (Lor : ∀ s∈J,∀ p y,y∈(A.chart p).target→∃ I : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (F.G s p y) a b=graphMinkowskiPair (I a) (I b))
    (initial : ∀ s (S : s∈J), ∃ p : B,
      let y := A.chart p p
      let G := (F.nativeSharp s).metricAt 0 p
      let z := actualFillingNativeADMRead p y
      let W := actualAxisRepack.symm ((1:ℝ),(C s S).v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0)
    (hand : ∀ s (S : s∈J),∀ p y,y∈(A.chart p).target→(A.chart p).symm y∈V→
      let z := actualAxisRepack.symm (lo,y)
      let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) (1+(hi-lo))
      0<fderiv ℝ θ z (actualAxisRepack.symm (1,(C s S).v p y))) :
    ∃ M≥1,∀ s∈J,∀ (u : B→ᵇℝ)
      (UC : ∀ p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target)
      (P : (F.nativeSharp s).pressureAdmissible 0 u),
      actualFillingCompactADMPhysicalResidual A (F.nativeSharp s) 0 u=0 →
      (∀ x∈K,u x∈Icc lo hi) →
      let R := (F.nativeSharp s).registerSameHeight 0 u (fun p=>(UC p).of_le (by simp)) P
      let v := fun x=>R.writtenFixedComparisonAngle w x (A.chart x x)
      (∀ x∈K\interior K,v x≤rim) →
      ∀ x∈K,v x∈Icc 1 M := by
  let c := 1+(hi-lo)
  let bH := 1+2*(hi-lo)
  let G (s : ℝ) (p : B) := (F.nativeSharp s).metricAt 0 p
  obtain ⟨a,b,E,L,a₀,b₀,E₀,L₀,rooms⟩ :=
    c30rTod5_the_actual_compact_true_block_and_one_fixed_sharp_clock_pay_all_its_native_weight_rooms
      A G w c lo hi J Jc K Kc V Vo KV O Oo contains chart GS det WC temp
  let d := c30rLead14OriginalWeightedConstant a b E L*(bH^2+bH)
  let e := (3/32:ℝ)*(L^((1/2):ℝ))^2
  have bH₁ : 1≤bH := by dsimp only [bH]; linarith only [hh]
  have d₀ : 0≤d := mul_nonneg
    (c30rLead14_original_graph_universal_weight_constant_nonnegative a b E L a₀ b₀ E₀ L₀)
    (add_nonneg (sq_nonneg _) (zero_le_one.trans bH₁))
  have e₀ : 0<e := mul_pos (by norm_num) (sq_pos_of_pos (Real.rpow_pos_of_pos L₀ _))
  let β := 8+(d+1)/e
  have β₈ : 8≤β := le_add_of_nonneg_right (div_nonneg (add_nonneg d₀ zero_le_one) e₀.le)
  have fixed : c30rLead14OriginalWeightedConstant a b E L*(bH^2+bH)<
      (3/32)*β*(L^((1/2):ℝ))^2 := by
    change d<_
    have f : (3/32:ℝ)*β*(L^((1/2):ℝ))^2=e*β := by dsimp only [e]; ring
    rw [f]
    have h : e*β=e*8+(d+1) := by
      dsimp only [β]
      field_simp [e₀.ne'] <;> ring
    rw [h]
    linarith only [e₀]
  let M := Real.exp (Real.log (max 2 rim)+β*Real.log bH)
  have M₁ : 1≤M := by
    change 1≤Real.exp _
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr
      (add_nonneg (Real.log_nonneg ((by norm_num : (1:ℝ)≤2).trans (le_max_left 2 rim)))
        (mul_nonneg ((by norm_num : (0:ℝ)≤8).trans β₈) (Real.log_nonneg bH₁)))
  refine ⟨M,M₁,?_⟩
  intro s S u UC P eq uH R v boundary
  have time (p : B) (z : SpaceTimeModel) (Y : (actualAxisRepack z).2∈(A.chart p).target)
      (qV : (A.chart p).symm (actualAxisRepack z).2∈V) :
      let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c
      0<graphActualClockSquare (G s p) θ z ∧
        0<fderiv ℝ θ z (actualAxisRepack.symm (1,(C s S).v p (actualAxisRepack z).2)) := by
    intro θ
    let y := (actualAxisRepack z).2
    let Z := actualAxisRepack.symm (lo,y)
    have zy : (actualAxisRepack z).2=(actualAxisRepack Z).2 := by
      simp only [Z,y,ContinuousLinearEquiv.apply_symm_apply]
    have dw := ((WC p).contDiffAt ((A.chart p).open_target.mem_nhds Y)).differentiableAt (by simp)
    obtain ⟨df,sq⟩ :=
      c30rTod2_true_stationary_comparison_clock_has_the_same_covector_and_pressure_at_every_height
        A F s p (w∘(A.chart p).symm) c z Z zy dw
    change fderiv ℝ θ z=fderiv ℝ θ Z at df
    change graphActualClockSquare (G s p) θ z=graphActualClockSquare (G s p) θ Z at sq
    rw [df,sq]
    exact ⟨temp p (s,Z) (contains p s y S Y qV lo ⟨le_rfl,hh⟩),hand s S p y Y qV⟩
  let σ := fun x=>u x-w x+c
  have top (x : B) (X : x∈K) : σ x≤bH := by
    change u x-w x+(1+(hi-lo))≤1+2*(hi-lo)
    linarith only [(uH x X).2,(wH x X).1]
  have bottom (x : B) (X : x∈K) : 1≤σ x := by
    change 1≤u x-w x+(1+(hi-lo))
    linarith only [(uH x X).1,(wH x X).2]
  have rm (x : B) (X : x∈interior K) :
      ∃ p : B, x∈(A.chart p).source ∧
        let y := A.chart p x
        let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c
        let h := (u:B→ℝ)∘(A.chart p).symm
        C30RLead14OriginalWeightedReserve (G s p) θ (actualGraphTiltedRepackImmersion h y) a b E L := by
    have XK := interior_subset X
    obtain ⟨p,H,res⟩ := rooms x XK
    have h : (u∘(A.chart p).symm) (A.chart p x)=u x := by
      exact congrArg (fun q : B=>u q) ((A.chart p).left_inv H)
    refine ⟨p,H,?_⟩
    change C30RLead14OriginalWeightedReserve (G s p)
      (c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c)
      (actualAxisRepack.symm (((u:B→ℝ)∘(A.chart p).symm) (A.chart p x),A.chart p x)) a b E L
    rw [h]
    exact res s S (u x) (uH x XK)
  intro x X
  have est := c30rTod2_the_same_actual_sharp_maximal_graph_absorbs_its_true_core_angle_from_whichever_genuine_receiving_chart_pays_the_clock_reserve
    A F s (C s S) u w wC UC WC P eq (Lor s S) (initial s S) K V Kc Vo KV
    c a b E L bH β 1 rim a₀ b₀ E₀ L₀ β₈ zero_lt_one rim1 fixed time top
    (fun y Y _=>boundary y Y) rm x X (bottom x X)
  simpa only [Real.log_one,sub_zero,M] using est

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_one_genuine_compact_clock_and_its_actual_finite_ambient_readers_pay_uniform_core_or_join_angles_for_the_same_positive_maximal_graphs
