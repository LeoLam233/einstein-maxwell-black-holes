import C30RSeatSpin.OriginalPhysicalOneTrueCompactComparisonAtlasPaysItsUniformWeightedAngleForEveryActualLaterGraphR2

/-! This is the actual input to the local compactness theorem of the
same fixed physical filling. It keeps the chosen clock and reference
height on one compact true block, then earns the single M and
the exact positive affine column in each of its interior native rooms. -/

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction BigOperators
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B] [Nonempty B] [PreconnectedSpace B]
  [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]

/-- The prices come from a real parameter band and real retained
metric-room readers. In particular neither a weighted angle constant,
per-graph interior slopes, nor separate ambient bounds are fields. -/
structure C30RTod2ActualFixedComparisonBlockOfTheSameFilling
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (t : ℕ→ℝ) (u : ℕ→B→ᵇℝ)
    (UC : ∀ n p,ContDiffOn ℝ ∞ (u n∘(A.chart p).symm) (A.chart p).target)
    (P : ∀ n,(F.nativeSharp (t n)).pressureAdmissible 0 (u n)) where
  J : Set ℝ
  compactBand : IsCompact J
  sJ : s∈J
  K : Set B
  compactCore : IsCompact K
  V : Set B
  openBuffer : IsOpen V
  Ksub : K⊆V
  w : B→ℝ
  continuousReference : Continuous w
  smoothReference : ∀ p,ContDiffOn ℝ ∞ (w∘(A.chart p).symm) (A.chart p).target
  H : ℝ
  Hnonneg : 0≤H
  rim : ℝ
  rimOne : 1≤rim
  referenceHeight : ∀ x∈K,w x∈Icc (-H) H
  O : B→Set (ℝ×SpaceTimeModel)
  openRooms : ∀ p,IsOpen (O p)
  retainedRooms : ∀ p r y,r∈J→y∈(A.chart p).target→(A.chart p).symm y∈V→
    ∀ h∈Icc (-H) H,(r,actualAxisRepack.symm (h,y))∈O p
  roomTarget : ∀ p z,z∈O p→(actualAxisRepack z.2).2∈(A.chart p).target
  joint : ∀ p a b,ContDiffOn ℝ ∞
    (fun z : ℝ×SpaceTimeModel=>(F.nativeSharp z.1).metricAt 0 p z.2 a b) (O p)
  det : ∀ p z,z∈O p→IsUnit ((F.nativeSharp z.1).metricAt 0 p z.2).det
  temporal : ∀ p z,z∈O p→0<graphActualClockSquare
    ((F.nativeSharp z.1).metricAt 0 p)
    (c30rTod5TrueComparisonClock (w∘(A.chart p).symm) (1+(H-(-H)))) z.2
  C : ∀ r∈J,C30RTod5PhysicalFutureAffineColumn A F r
  lorentz : ∀ r∈J,∀ p y,y∈(A.chart p).target→∃ I : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
    ∀ a b,actualFillingPair4 (F.G r p y) a b=graphMinkowskiPair (I a) (I b)
  orientationSeed : ∀ r (R : r∈J),∃ p : B,
    let y := A.chart p p
    let G := (F.nativeSharp r).metricAt 0 p
    let z := actualFillingNativeADMRead p y
    let W := actualAxisRepack.symm ((1:ℝ),(C r R).v p y)
    chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0
  zeroHand : ∀ r (R : r∈J),∀ p y,y∈(A.chart p).target→(A.chart p).symm y∈V→
    let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) (1+(H-(-H)))
    0<fderiv ℝ θ (actualAxisRepack.symm (0,y)) (actualAxisRepack.symm (1,(C r R).v p y))
  N : ℕ
  parameters : ∀ n≥N,t n∈J
  heights : ∀ n≥N,∀ x∈K,u n x∈Icc (-H) H
  boundary : ∀ n≥N,∀ x∈K\interior K,
    let R := (F.nativeSharp (t n)).registerSameHeight 0 (u n) (fun p=>(UC n p).of_le (by simp)) (P n)
    R.writtenFixedComparisonAngle w x (A.chart x x)≤rim

private theorem c30rTod2_the_same_affine_reference_covector_in_a_retained_room_is_independent_of_its_true_height
    (w : SpaceModel→ℝ) (c a b : ℝ) (y : SpaceModel) (D : DifferentiableAt ℝ w y) :
    fderiv ℝ (c30rTod5TrueComparisonClock w c) (actualAxisRepack.symm (a,y)) =
      fderiv ℝ (c30rTod5TrueComparisonClock w c) (actualAxisRepack.symm (b,y)) := by
  let q (t : ℝ) := actualAxisRepack.symm (t,y)
  let θ := c30rTod5TrueComparisonClock w c
  have H (t : ℝ) : graphActualClockCovector θ (q t) =
      actualFillingTimeGraphConormal (fun i=>fderiv ℝ w y (endUnitAxis i)) := by
    have e : (actualAxisRepack (q t)).2=y := by simp only [q,ContinuousLinearEquiv.apply_symm_apply]
    have C := c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height w c (q t)
      (by rw [e]; exact D)
    change graphActualClockCovector θ (q t)=_ at C
    simpa only [e] using C
  change fderiv ℝ θ (q a)=fderiv ℝ θ (q b)
  have E := (H a).trans (H b).symm
  apply ContinuousLinearMap.ext
  intro v
  rw [←sum_smul_eAxis v]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl (fun i _=>congrArg (fun z : ℝ=>v i*z) (congrFun E i))

/-- The very same neighboring positive graphs obtain the precise
observer-room data used by compactness: a fixed smooth height and
one measured angle bound, plus a strictly future normalized-clock
germ at the limiting parameter. -/
theorem c30rTod2_one_actual_retained_comparison_block_supplies_each_native_limit_observer_room_without_supplying_its_angle_or_limit_column
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (t : ℕ→ℝ) (u : ℕ→B→ᵇℝ)
    (UC : ∀ n p,ContDiffOn ℝ ∞ (u n∘(A.chart p).symm) (A.chart p).target)
    (P : ∀ n,(F.nativeSharp (t n)).pressureAdmissible 0 (u n))
    (Z : ∀ n,actualFillingCompactADMPhysicalResidual A (F.nativeSharp (t n)) 0 (u n)=0)
    (B₀ : C30RTod2ActualFixedComparisonBlockOfTheSameFilling A F s t u UC P)
    (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target)
    (K : (A.chart p).symm y∈interior B₀.K) :
    ∃ (w : B→ℝ) (O : Set B) (c : ℝ) (v : SpaceModel) (N : ℕ) (M : ℝ),
      (∀ j,ContDiffOn ℝ ∞ (w∘(A.chart j).symm) (A.chart j).target) ∧
      IsOpen O ∧ (A.chart p).symm y∈O ∧ 0≤M ∧
      (∀ n≥N,∀ x∈O,
        let R := (F.nativeSharp (t n)).registerSameHeight 0 (u n)
          (fun j=>(UC n j).of_le (by simp)) (P n)
        R.writtenFixedComparisonAngle w x (A.chart x x)∈Icc 1 M) ∧
      (let G := (F.nativeSharp s).metricAt 0 p
       let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c
       let z := actualAxisRepack.symm (0,y)
       let W := actualAxisRepack.symm ((1:ℝ),v)
       0<graphActualClockSquare G θ z ∧ chartB G z W W<0 ∧ 0<fderiv ℝ θ z W) := by
  let c := 1+(B₀.H-(-B₀.H))
  have hand (r : ℝ) (R : r∈B₀.J) (j : B) (q : SpaceModel)
      (Yq : q∈(A.chart j).target) (Vq : (A.chart j).symm q∈B₀.V) :
      let θ := c30rTod5TrueComparisonClock (B₀.w∘(A.chart j).symm) c
      0<fderiv ℝ θ (actualAxisRepack.symm (-B₀.H,q)) (actualAxisRepack.symm (1,(B₀.C r R).v j q)) := by
    intro θ
    have D := ((B₀.smoothReference j).contDiffAt ((A.chart j).open_target.mem_nhds Yq)).differentiableAt (by simp)
    have h := c30rTod2_the_same_affine_reference_covector_in_a_retained_room_is_independent_of_its_true_height
      (B₀.w∘(A.chart j).symm) c (-B₀.H) 0 q D
    change fderiv ℝ θ (actualAxisRepack.symm (-B₀.H,q))=fderiv ℝ θ (actualAxisRepack.symm (0,q)) at h
    rw [h]
    exact B₀.zeroHand r R j q Yq Vq
  obtain ⟨M,M₁,E⟩ :=
    c30rTod2_one_genuine_compact_clock_and_its_actual_finite_ambient_readers_pay_uniform_core_or_join_angles_for_the_same_positive_maximal_graphs
      A F B₀.J B₀.compactBand B₀.K B₀.compactCore B₀.V B₀.openBuffer B₀.Ksub
      B₀.w B₀.continuousReference B₀.smoothReference (-B₀.H) B₀.H B₀.rim
      ((neg_nonpos.mpr B₀.Hnonneg).trans B₀.Hnonneg) B₀.rimOne B₀.referenceHeight
      B₀.O B₀.openRooms B₀.retainedRooms B₀.roomTarget B₀.joint B₀.det B₀.temporal
      B₀.C B₀.lorentz B₀.orientationSeed hand
  refine ⟨B₀.w,interior B₀.K,c,(B₀.C s B₀.sJ).v p y,B₀.N,M,
    B₀.smoothReference,isOpen_interior,K,zero_le_one.trans M₁,?_,?_⟩
  · intro n nN x X
    exact E (t n) (B₀.parameters n nN) (u n) (UC n) (P n) (Z n)
      (B₀.heights n nN) (B₀.boundary n nN) x (interior_subset X)
  · have V := B₀.Ksub (interior_subset K)
    have h0 : (0:ℝ)∈Icc (-B₀.H) B₀.H := ⟨neg_nonpos.mpr B₀.Hnonneg,B₀.Hnonneg⟩
    let G := (F.nativeSharp s).metricAt 0 p
    let θ := c30rTod5TrueComparisonClock (B₀.w∘(A.chart p).symm) c
    let z := actualAxisRepack.symm ((0:ℝ),y)
    let w := actualAxisRepack.symm ((1:ℝ),(B₀.C s B₀.sJ).v p y)
    have inz : (s,z)∈B₀.O p := B₀.retainedRooms p s y B₀.sJ Y V 0 h0
    have time : 0<graphActualClockSquare G θ z := B₀.temporal p (s,z) inz
    have sage : chartB G z w w<0 := (B₀.C s B₀.sJ).actualTimelike p y Y
    have clock : 0<fderiv ℝ θ z w := B₀.zeroHand s B₀.sJ p y Y V
    change 0<graphActualClockSquare G θ z ∧ chartB G z w w<0 ∧ 0<fderiv ℝ θ z w
    exact ⟨time,sage,clock⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_one_actual_retained_comparison_block_supplies_each_native_limit_observer_room_without_supplying_its_angle_or_limit_column
