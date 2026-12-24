import C30RTod5OnePhysicalOldGraphAngleR6
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_GRAPH_SLOPE_SAME_C2_HEIGHT_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff Matrix BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B]

/-- The comparison clock is the graph's real defining function, plus a
constant. No assumption about the unshifted stationary clock is made. -/
def c30rTod5TrueComparisonClock (w : SpaceModel→ℝ) (c : ℝ) (z : SpaceTimeModel) : ℝ :=
  axisRead 0 z-w (actualAxisRepack z).2+c

theorem c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height
    (w : SpaceModel→ℝ) (c : ℝ) (z : SpaceTimeModel)
    (d : DifferentiableAt ℝ w (actualAxisRepack z).2) :
    graphActualClockCovector (c30rTod5TrueComparisonClock w c) z =
      actualFillingTimeGraphConormal
        (fun i=>(fderiv ℝ w (actualAxisRepack z).2) (endUnitAxis i)) := by
  let π : SpaceTimeModel→L[ℝ]SpaceModel :=
    (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
  let T := axisRead (0 : Ix4)
  have hD : HasFDerivAt (c30rTod5TrueComparisonClock w c)
      (T-(fderiv ℝ w (π z)).comp π) z := by
    exact (T.hasFDerivAt.sub (d.hasFDerivAt.comp z π.hasFDerivAt)).add_const c
  have p₀ : π (eAxis 0)=0 := by
    change (actualAxisRepack (eAxis 0)).2=0
    rw [actual_axisRepack_axis0]
  have p₁ (i : Ix3) : π (eAxis i.succ)=endUnitAxis i := by
    ext j
    change (eAxis i.succ) j.succ=endUnitAxis i j
    simp [eAxis,endUnitAxis,eq_comm]
  funext i
  change (fderiv ℝ (c30rTod5TrueComparisonClock w c) z) (eAxis i)=_
  rw [hD.fderiv]
  refine Fin.cases ?_ (fun j=>?_) i
  · change T (eAxis 0)-(fderiv ℝ w (π z)) (π (eAxis 0))=1
    rw [p₀,map_zero,sub_zero]
    rfl
  · change T (eAxis j.succ)-(fderiv ℝ w (π z)) (π (eAxis j.succ))=
      -(fderiv ℝ w (π z)) (endUnitAxis j)
    rw [p₁]
    simp [T,axisRead,eAxis,Ne.symm j.succ_ne_zero]

private theorem c30rTod5_fixed_height_angle_pairing_transport
    (T K Q : Matrix Ix4 Ix4 ℝ) (a b : Ix4→ℝ) (tk : T*K=1) :
    let a' := T.transpose.mulVec a
    let b' := T.transpose.mulVec b
    a' ⬝ᵥ ((K*Q*K.transpose) *ᵥ b')=a ⬝ᵥ (Q *ᵥ b) := by
  intro a' b'
  have H := (actualFilling_stationary_norm_pressure_transport T K Q b tk).1
  change (T.transpose.mulVec a) ⬝ᵥ ((K*Q*K.transpose) *ᵥ (T.transpose.mulVec b))=_
  rw [H,actualFilling_dot_pair_transpose_vector,Matrix.mulVec_mulVec,tk,Matrix.one_mulVec]

def c30rTod5WrittenComparisonPressure (G : Matrix Ix4 Ix4 ℝ) (b : Ix4→ℝ) : ℝ :=
  -(b ⬝ᵥ (G⁻¹ *ᵥ b))

def c30rTod5WrittenComparisonAngle (G : Matrix Ix4 Ix4 ℝ) (a b : Ix4→ℝ) (P : ℝ) : ℝ :=
  ((-(c30rTod5WrittenComparisonPressure G b)^(-(1/2):ℝ))*(a ⬝ᵥ (G⁻¹ *ᵥ b)))/Real.sqrt P

theorem c30rTod5_written_comparison_angle_is_the_exact_same_original_normal_pairing
    (G : Cov2) (p : GraphSlopeField) (w : SpaceModel→ℝ) (c : ℝ) (z : SpaceTimeModel)
    (S : (G z).transpose=G z) (U : IsUnit (G z).det)
    (d : DifferentiableAt ℝ w (actualAxisRepack z).2) :
    let a := actualFillingTimeGraphConormal (p z)
    let b := actualFillingTimeGraphConormal
      (fun i=>(fderiv ℝ w (actualAxisRepack z).2) (endUnitAxis i))
    c30rTod5WrittenComparisonAngle (G z) a b (stationaryGraphPressure G p z)=
      -chartB G z (stationaryGraphNormalCoord G p z)
        (graphActualTemporalObserver G (c30rTod5TrueComparisonClock w c) z) := by
  intro a b
  let σ := c30rTod5TrueComparisonClock w c
  let Q := (G z)⁻¹
  let P := stationaryGraphPressure G p z
  let q := c30rTod5WrittenComparisonPressure (G z) b
  have dd : graphActualClockCovector σ z=b :=
    c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height w c z d
  have sq : graphActualClockSquare G σ z=q := by
    unfold graphActualClockSquare graphActualClockGradient
    rw [dd]
    rfl
  have V (i : Ix4) : graphActualTemporalObserver G σ z i=
      (-(q^(-(1/2):ℝ)))*(Q*ᵥ b) i := by
    unfold graphActualTemporalObserver graphActualClockGradient
    rw [sq,dd]
    rfl
  have L := actualGraph_written_same_physical_normal_lowering G p z S U
    (graphActualTemporalObserver G σ z)
  change (-(q^(-(1/2):ℝ)))*(a ⬝ᵥ (Q*ᵥ b))/Real.sqrt P=_
  rw [L]
  change _= -(-(∑ i : Ix4,a i*graphActualTemporalObserver G σ z i)/Real.sqrt P)
  simp only [V,dotProduct]
  simp_rw [show ∀ i : Ix4,a i*(-(q^(-(1/2):ℝ))*(Q*ᵥ b) i)=
      (-(q^(-(1/2):ℝ)))*(a i*(Q*ᵥ b) i) from fun i=>by ring,←Finset.mul_sum]
  ring

def ActualFillingC2RegisteredGraphData.writtenFixedComparisonPressure
    {A : ActualSpatialMetricAtlas B} (V : ActualFillingC2RegisteredGraphData A)
    (u₀ : B→ℝ) (p : B) (y : SpaceModel) : ℝ :=
  c30rTod5WrittenComparisonPressure (V.G p (V.read p y))
    (actualFillingTimeGraphConormal (actualFillingNativeGraphSlope A u₀ p (V.read p y)))

def ActualFillingC2RegisteredGraphData.writtenFixedComparisonAngle
    {A : ActualSpatialMetricAtlas B} (V : ActualFillingC2RegisteredGraphData A)
    (u₀ : B→ℝ) (p : B) (y : SpaceModel) : ℝ :=
  c30rTod5WrittenComparisonAngle (V.G p (V.read p y))
    (actualFillingTimeGraphConormal (V.slope p (V.read p y)))
    (actualFillingTimeGraphConormal (actualFillingNativeGraphSlope A u₀ p (V.read p y)))
    (V.writtenPressure p y)

/-- Both conormals are differentials of actual heights on the same orbit
base. The comparison conormal need not be timelike on all of the fill.
Their mixed contraction and the comparison pressure agree on every
original chart overlap. -/
theorem ActualFillingC2RegisteredGraphData.fixed_height_pressure_and_angle_are_one_physical_scalar_each
    {A : ActualSpatialMetricAtlas B} (V : ActualFillingC2RegisteredGraphData A) (u₀ : B→ℝ)
    (readSpace : ∀ p y,y∈(A.chart p).target→(actualAxisRepack (V.read p y)).2=y)
    (C : ∀ p,ContDiffOn ℝ 2 (u₀∘(A.chart p).symm) (A.chart p).target)
    (p q x : B) (X : x∈(A.chart p).source∩(A.chart q).source) :
    V.writtenFixedComparisonPressure u₀ p (A.chart p x)=V.writtenFixedComparisonPressure u₀ q (A.chart q x) ∧
    V.writtenFixedComparisonAngle u₀ p (A.chart p x)=V.writtenFixedComparisonAngle u₀ q (A.chart q x) := by
  let y := A.chart p x
  let z := A.chart q x
  let J := actualSpatialJacobian (A.transition p q) y
  let T := actualFillingStationaryBlock J
  let K := actualFillingStationaryBlock J⁻¹
  let G := V.G q (V.read q z)
  let H := V.G p (V.read p y)
  let a := actualFillingTimeGraphConormal (V.slope q (V.read q z))
  let ap := actualFillingTimeGraphConormal (V.slope p (V.read p y))
  let b := actualFillingTimeGraphConormal (actualFillingNativeGraphSlope A u₀ q (V.read q z))
  let bp := actualFillingTimeGraphConormal (actualFillingNativeGraphSlope A u₀ p (V.read p y))
  have m : H=T.transpose*G*T := V.metricChange p q x X
  have jU : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    intro Z
    have N : H.det<0 := V.negative p y ((A.chart p).map_source X.1)
    rw [m,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
      show T.det=J.det from actualFilling_stationary_block_determinant J,Z,zero_mul,zero_mul] at N
    exact lt_irrefl _ N
  have gU : IsUnit G.det := isUnit_iff_ne_zero.mpr (V.negative q z ((A.chart q).map_source X.2)).ne
  have i : T*K=1 := by
    change actualFillingStationaryBlock J*actualFillingStationaryBlock J⁻¹=1
    rw [actualFilling_stationary_block_product,Matrix.mul_nonsing_inv _ jU,actualFilling_stationary_block_one]
  have f : ap=T.transpose.mulVec a := by
    unfold ap
    rw [show V.slope p (V.read p y)=J.transpose.mulVec (V.slope q (V.read q z)) from V.slopeChange p q x X]
    exact (actualFilling_stationary_block_conormal_pull_same J (V.slope q (V.read q z))).symm
  have ff : bp=T.transpose.mulVec b := by
    unfold bp
    rw [actualFilling_native_graph_slope_same_C2_chart_covector A u₀ V.read readSpace C p q x X]
    exact (actualFilling_stationary_block_conormal_pull_same J
      (actualFillingNativeGraphSlope A u₀ q (V.read q z))).symm
  have h : H⁻¹=K*G⁻¹*K.transpose := by rw [m]; exact actualFilling_stationary_written_inverse_pull J G jU gU
  have hpp : c30rTod5WrittenComparisonPressure H bp=c30rTod5WrittenComparisonPressure G b := by
    unfold c30rTod5WrittenComparisonPressure
    rw [ff,h]
    exact congrArg Neg.neg (c30rTod5_fixed_height_angle_pairing_transport T K G⁻¹ b b i)
  have hab : ap ⬝ᵥ (H⁻¹*ᵥbp)=a ⬝ᵥ (G⁻¹*ᵥ b) := by
    rw [f,ff,h]
    exact c30rTod5_fixed_height_angle_pairing_transport T K G⁻¹ a b i
  refine ⟨hpp,?_⟩
  change c30rTod5WrittenComparisonAngle H ap bp (V.writtenPressure p y)=
    c30rTod5WrittenComparisonAngle G a b (V.writtenPressure q z)
  unfold c30rTod5WrittenComparisonAngle
  rw [hpp,hab,V.writtenPressure_same_physical_point p q x X]

/-- The observer from one fixed late graph can now be used on an entire
retained true compact piece. Its angle with any current finite graph
is one continuous function wherever that comparison clock is temporal,
is read in every original chart, and uses the original unit graph
normal. The defining function may be shifted without changing the
angle. No spacelikeness of the comparison graph on the discarded
portion of the filling or timelikeness of the Killing vector is used. -/
theorem ActualFillingC2RegisteredGraphData.the_same_fixed_height_owns_one_continuous_physical_angle_on_the_retained_piece
    {A : ActualSpatialMetricAtlas B} (V : ActualFillingC2RegisteredGraphData A) (u₀ : B→ℝ)
    (readSpace : ∀ p y,y∈(A.chart p).target→(actualAxisRepack (V.read p y)).2=y)
    (C : ∀ p,ContDiffOn ℝ 2 (u₀∘(A.chart p).symm) (A.chart p).target)
    (S : ∀ p y,y∈(A.chart p).target→(V.G p (V.read p y)).transpose=V.G p (V.read p y)) :
    let Q := fun p=>V.writtenFixedComparisonPressure u₀ p (A.chart p p)
    let v := fun p=>V.writtenFixedComparisonAngle u₀ p (A.chart p p)
    Continuous Q ∧ (∀ x,0<Q x→ContinuousAt v x) ∧
      ∀ p y,y∈(A.chart p).target→∀ c : ℝ,
        let σ := c30rTod5TrueComparisonClock (u₀∘(A.chart p).symm) c
        Q ((A.chart p).symm y)=graphActualClockSquare (V.G p) σ (V.read p y) ∧
        v ((A.chart p).symm y)= -chartB (V.G p) (V.read p y)
          (stationaryGraphNormalCoord (V.G p) (V.slope p) (V.read p y))
          (graphActualTemporalObserver (V.G p) σ (V.read p y)) := by
  intro Q v
  have reads (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      Q ((A.chart p).symm y)=V.writtenFixedComparisonPressure u₀ p y ∧
      v ((A.chart p).symm y)=V.writtenFixedComparisonAngle u₀ p y := by
    let x := (A.chart p).symm y
    have F := V.fixed_height_pressure_and_angle_are_one_physical_scalar_each u₀ readSpace C x p x
      ⟨A.memSource x,(A.chart p).symm.map_source Y⟩
    change Q x=V.writtenFixedComparisonPressure u₀ p (A.chart p x) ∧
      v x=V.writtenFixedComparisonAngle u₀ p (A.chart p x) at F
    have R : A.chart p x=y := (A.chart p).right_inv Y
    rwa [R] at F
  have loc (p : B) :
      let e := A.chart p
      ContinuousOn (V.writtenFixedComparisonPressure u₀ p) e.target ∧
      ∀ y∈e.target,0<V.writtenFixedComparisonPressure u₀ p y→
        ContinuousAt (V.writtenFixedComparisonAngle u₀ p) y := by
    intro e
    let O := e.target
    let G := fun y=>V.G p (V.read p y)
    let a := fun y=>actualFillingTimeGraphConormal (V.slope p (V.read p y))
    let b := fun y=>actualFillingTimeGraphConormal (actualFillingNativeGraphSlope A u₀ p (V.read p y))
    have inv (i j : Ix4) : ContinuousOn (fun y=>(G y)⁻¹ i j) O :=
      (actualMatrix_inverse_coefficient_contDiffOn O G (V.metricSmooth p)
        (fun y Y=>(V.negative p y Y).ne) i j).continuousOn
    have aa (i : Ix4) : ContinuousOn (fun y=>a y i) O := by
      cases i using Fin.cases with
      | zero => exact continuousOn_const
      | succ j => exact (V.slopeC1 p j).continuousOn.neg
    have bb (i : Ix4) : ContinuousOn (fun y=>b y i) O := by
      cases i using Fin.cases with
      | zero => exact continuousOn_const
      | succ j => exact (actualFilling_native_graph_slope_C1_from_same_C2_height A u₀ V.read
          readSpace C p j).continuousOn.neg
    have dot (r t : SpaceModel→Ix4→ℝ) (rs : ∀ i,ContinuousOn (fun x=>r x i) O)
        (ts : ∀ i,ContinuousOn (fun x=>t x i) O) :
        ContinuousOn (fun x=>r x ⬝ᵥ ((G x)⁻¹ *ᵥ t x)) O := by
      simp only [dotProduct,Matrix.mulVec]
      exact continuousOn_finset_sum _ (fun i _=>(rs i).mul
        (continuousOn_finset_sum _ (fun j _=>(inv i j).mul (ts j))))
    have cb : ContinuousOn (V.writtenFixedComparisonPressure u₀ p) O :=
      (dot b b bb bb).neg
    have ca : ContinuousOn (V.writtenPressure p) O := by
      apply ((dot a a aa aa).neg).congr
      intro y Y
      exact actualFilling_true_pressure_same_full_conormal_quadratic (V.G p) (V.slope p)
        (V.read p y) (V.inverseSymmetric p y Y)
    refine ⟨cb,?_⟩
    intro y Y P
    have ny : O∈𝓝 y := e.open_target.mem_nhds Y
    have obs := (Real.contDiffAt_rpow_const_of_ne (n:=∞) (p:=(-(1/2:ℝ))) P.ne').continuousAt
    have qb : ContinuousAt (fun y=>(V.writtenFixedComparisonPressure u₀ p y)^(-(1/2):ℝ)) y :=
      obs.comp (cb.continuousAt ny)
    exact (qb.neg.mul ((dot a b aa bb).continuousAt ny)).div
      (Real.continuous_sqrt.continuousAt.comp (ca.continuousAt ny))
      (Real.sqrt_pos.mpr (V.pressure p y Y)).ne'
  have eQ (x : B) :
      Q=ᶠ[𝓝 x] V.writtenFixedComparisonPressure u₀ x∘(A.chart x) := by
    filter_upwards [(A.chart x).open_source.mem_nhds (A.memSource x)] with p P
    have F := (reads x (A.chart x p) ((A.chart x).map_source P)).1
    rwa [(A.chart x).left_inv P] at F
  have ev (x : B) :
      v=ᶠ[𝓝 x] V.writtenFixedComparisonAngle u₀ x∘(A.chart x) := by
    filter_upwards [(A.chart x).open_source.mem_nhds (A.memSource x)] with p P
    have F := (reads x (A.chart x p) ((A.chart x).map_source P)).2
    rwa [(A.chart x).left_inv P] at F
  refine ⟨continuous_iff_continuousAt.mpr ?_,?_,?_⟩
  · intro x
    have n := (A.chart x).open_source.mem_nhds (A.memSource x)
    have m := (A.chart x).open_target.mem_nhds ((A.chart x).map_source (A.memSource x))
    exact (((loc x).1.continuousAt m).comp ((A.chart x).continuousOn.continuousAt n)).congr_of_eventuallyEq (eQ x)
  · intro x X
    have Z := (A.chart x).map_source (A.memSource x)
    have n := (A.chart x).open_source.mem_nhds (A.memSource x)
    have H : 0<V.writtenFixedComparisonPressure u₀ x (A.chart x x) := X
    exact (((loc x).2 _ Z H).comp ((A.chart x).continuousOn.continuousAt n)).congr_of_eventuallyEq (ev x)
  · intro p y Y c σ
    let w := u₀∘(A.chart p).symm
    let z := V.read p y
    have d : DifferentiableAt ℝ w (actualAxisRepack z).2 := by
      change DifferentiableAt ℝ w (actualAxisRepack (V.read p y)).2
      rw [readSpace p y Y]
      exact ((C p).contDiffAt ((A.chart p).open_target.mem_nhds Y)).differentiableAt (by norm_num)
    have col := c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height w c z d
    have R := reads p y Y
    refine ⟨R.1.trans ?_, R.2.trans ?_⟩
    · unfold graphActualClockSquare graphActualClockGradient
      rw [show graphActualClockCovector σ z=actualFillingTimeGraphConormal
        (actualFillingNativeGraphSlope A u₀ p z) from col]
      rfl
    · exact c30rTod5_written_comparison_angle_is_the_exact_same_original_normal_pairing
        (V.G p) (V.slope p) w c z (S p y Y) (isUnit_iff_ne_zero.mpr (V.negative p y Y).ne) d

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height
#print axioms EMClassification.Tod4.c30rTod5_written_comparison_angle_is_the_exact_same_original_normal_pairing
#print axioms EMClassification.Tod4.ActualFillingC2RegisteredGraphData.the_same_fixed_height_owns_one_continuous_physical_angle_on_the_retained_piece
