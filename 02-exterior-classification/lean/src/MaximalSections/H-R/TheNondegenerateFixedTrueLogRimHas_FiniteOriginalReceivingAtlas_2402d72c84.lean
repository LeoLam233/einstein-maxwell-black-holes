import C30RTod5OneFixedTrueReceivingAtlasAtTheOldRimPaysTheSameInteriorMaximalAngleWithoutCenteringEveryChartAtItsMovingTestPointR2
import TOD4_DEGENERATE_END_ACTUAL_NH_DENSITY_REGULAR_ABS_R3
import C30RTod5TheActualBufferedCompactGraphPaysItsInteriorComparisonAngleFromItsOwnTrueRimR4

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

private def c30rTod5NondegLogBuffer (c z : ℝ) : ℝ := c*actualNHRegularAbs 1 z

private theorem nondegLogBuffer_smooth (c : ℝ) : ContDiff ℝ ∞ (c30rTod5NondegLogBuffer c) := by
  have S : ContDiff ℝ ∞ (fun x : ℝ=>x^2+(1:ℝ)^2) := (contDiff_id.pow 2).add contDiff_const
  exact contDiff_const.mul (S.sqrt (fun x=>(add_pos_of_nonneg_of_pos (sq_nonneg x) (by norm_num)).ne'))

/-- The comparison-time profile is the same actual time minus
c sqrt(1+log(r/e)^2). Its derivative is a member of the original
small two-sided clock wedge with exactly the old logarithmic
radial differential. Thus the same smooth signed time works even
though its value changes substantially across the whole slab. -/
theorem c30rTod5_actual_nondeg_log_buffer_clock_is_one_of_its_own_true_time_and_log_radius_covectors
    (c d : ℝ) (c0 : 0<c) (ell : SpaceModel→ℝ) (z : SpaceTimeModel)
    (ls : DifferentiableAt ℝ ell (actualAxisRepack z).2) :
    let w := fun y=>c30rTod5NondegLogBuffer c (ell y)
    ∃ k : ℝ,|k|≤c ∧
      fderiv ℝ (c30rTod5TrueComparisonClock w d) z =
      fderiv ℝ (c30rTod5TrueComparisonClock (fun y=>k*ell y) d) z := by
  intro w
  let π : SpaceTimeModel→L[ℝ]SpaceModel :=
    (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
  let x := π z
  let q := ell x
  let k := c*(q/actualNHRegularAbs 1 q)
  have D := ((actualNH_regularAbs_true_first_derivative 1 q zero_lt_one).const_mul c).hasFDerivAt.comp x ls.hasFDerivAt
  have A : fderiv ℝ w x=k • fderiv ℝ ell x := by
    rw [show fderiv ℝ w x=_ from D.fderiv]
    ext y
    change ((fderiv ℝ ell x) y)*k=k*((fderiv ℝ ell x) y)
    exact mul_comm _ _
  have E : fderiv ℝ (fun y=>k*ell y) x=k • fderiv ℝ ell x := ls.hasFDerivAt.const_mul k |>.fderiv
  have wd : DifferentiableAt ℝ w x := D.differentiableAt
  have ed : DifferentiableAt ℝ (fun y=>k*ell y) x := (ls.hasFDerivAt.const_mul k).differentiableAt
  have D₁ := ((axisRead (0:Ix4)).hasFDerivAt.sub (wd.hasFDerivAt.comp z π.hasFDerivAt)).add_const d
  have D₂ := ((axisRead (0:Ix4)).hasFDerivAt.sub (ed.hasFDerivAt.comp z π.hasFDerivAt)).add_const d
  have h₁ : HasFDerivAt (c30rTod5TrueComparisonClock w d) _ z := D₁
  have h₂ : HasFDerivAt (c30rTod5TrueComparisonClock (fun y=>k*ell y) d) _ z := D₂
  have b := (actualNH_regularAbs_stays_between_abs_and_abs_plus_param 1 q zero_lt_one).1
  have ba : 0<actualNHRegularAbs 1 q := actualNH_regularAbs_pos 1 q zero_lt_one
  refine ⟨k,?_,?_⟩
  · rw [show |k|=c*(|q|/actualNHRegularAbs 1 q) by dsimp only [k]; rw [abs_mul,abs_div,abs_of_pos c0,abs_of_pos ba]]
    exact mul_le_of_le_one_right c0.le ((div_le_one ba).mpr b)
  · rw [h₁.fderiv,h₂.fderiv,A,E]

variable {B : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B] [PreconnectedSpace B] [Nonempty B]
  [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]

/-- The original nondegenerate-end argument does not require
rescaled graph heights to tend to zero. For an arbitrary finite
uniform height bound H, the real logarithmic observer cuts off
both artificial edges at fixed log-ratio R, while staying at
least one on the central ratio slab. The closed graph's own
weighted inequality therefore supplies the entire inner angle
bound without an angle supplied on the outer artificial edges. -/
theorem c30rTod5_the_actual_nondegenerate_log_ratio_wall_gives_a_uniform_interior_angle_in_one_fixed_true_receiving_atlas
    (c H : ℝ) (cP : 0<c) (cB : c≤1/2) (H0 : 0≤H)
    (a b E L : ℝ) (a0 : 0≤a) (b0 : 0≤b) (E0 : 0≤E) (L0 : 0<L) :
    ∃ R>0,∃ M≥1,
      ∀ (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
        (s : ℝ) (C : C30RTod5PhysicalFutureAffineColumn A F s)
        (u : B→ᵇℝ) (ell : B→ℝ) (ellC : Continuous ell)
        (UC : ∀ p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target)
        (ES : ∀ p,ContDiffOn ℝ ∞ (ell∘(A.chart p).symm) (A.chart p).target)
        (P : (F.nativeSharp s).pressureAdmissible 0 u)
        (Z : actualFillingCompactADMPhysicalResidual A (F.nativeSharp s) 0 u=0)
        (Lor : ∀ p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
          ∀ v w,actualFillingPair4 (F.G s p y) v w=graphMinkowskiPair (J v) (J w))
        (init : ∃ p : B,
          let y := A.chart p p
          let G := (F.nativeSharp s).metricAt 0 p
          let x := actualFillingNativeADMRead p y
          let W := actualAxisRepack.symm ((1:ℝ),C.v p y)
          chartB G x (eAxis 0) (eAxis 0)<0 ∧ chartB G x W (eAxis 0)<0)
        (K V : Set B) (KC : IsCompact K) (Vo : IsOpen V) (KV : K⊆V)
        (uh : ∀ p∈K,|u p|≤H) (edge : ∀ p∈K\interior K,R≤|ell p|),
      let w := fun p=>c30rTod5NondegLogBuffer c (ell p)
      let d := H+2
      let U := (F.nativeSharp s).registerSameHeight 0 u (fun p=>(UC p).of_le (by simp)) P
      (∀ p x,(actualAxisRepack x).2∈(A.chart p).target→
        (A.chart p).symm (actualAxisRepack x).2∈V→
        ∀ k : ℝ,|k|≤c→
        let G := (F.nativeSharp s).metricAt 0 p
        let θ := c30rTod5TrueComparisonClock (fun y=>k*ell ((A.chart p).symm y)) d
        0<graphActualClockSquare G θ x ∧
        0<fderiv ℝ θ x (actualAxisRepack.symm (1,C.v p (actualAxisRepack x).2))) →
      (∀ x∈interior K,∃p,x∈(A.chart p).source ∧
        let y := A.chart p x
        let G := (F.nativeSharp s).metricAt 0 p
        let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) d
        let h := (u:B→ℝ)∘(A.chart p).symm
        C30RLead14OriginalWeightedReserve G θ (actualGraphTiltedRepackImmersion h y) a b E L) →
      ∀ p∈K,|ell p|≤1→U.writtenFixedComparisonAngle w p (A.chart p p)∈Icc 1 M := by
  let R := (2*H+3)/c
  have RP : 0<R := div_pos (by linarith only [H0]) cP
  let U0 := 2*H+2
  have Uge : 1≤U0 := by dsimp only [U0]; linarith only [H0]
  let q := (3/32:ℝ)*(L^((1/2):ℝ))^2
  have qP : 0<q := mul_pos (by norm_num) (sq_pos_of_pos (Real.rpow_pos_of_pos L0 _))
  let C0 := c30rLead14OriginalWeightedConstant a b E L*(U0^2+U0)
  have C0P : 0≤C0 :=
    mul_nonneg (c30rLead14_original_graph_universal_weight_constant_nonnegative a b E L a0 b0 E0 L0)
      (add_nonneg (sq_nonneg _) (zero_le_one.trans Uge))
  let β := 8+(C0+1)/q
  have β8 : 8≤β := le_add_of_nonneg_right (div_nonneg (add_nonneg C0P zero_le_one) qP.le)
  have W : C0<q*β := by
    have e : q*β=q*8+C0+1 := by dsimp only [β]; field_simp [qP.ne'] <;> ring
    rw [e]
    linarith only [qP]
  have W' : C0<(3/32:ℝ)*β*(L^((1/2):ℝ))^2 := by
    rw [show (3/32:ℝ)*β*(L^((1/2):ℝ))^2=q*β by dsimp only [q]; ring]
    exact W
  let M := Real.exp (Real.log (max 2 1)+β*(Real.log U0-Real.log 1))
  have M1 : 1≤M := by
    have v : 0≤Real.log (max (2:ℝ) 1) := Real.log_nonneg (le_max_right _ _)
    have w : 0≤Real.log U0-Real.log 1 := by rw [Real.log_one,sub_zero]; exact Real.log_nonneg Uge
    exact Real.one_le_exp (add_nonneg v (mul_nonneg (by linarith only [β8]) w))
  refine ⟨R,RP,M,M1,?_⟩
  intro A F s C u ell ellC UC ES P Z Lor init K V KC Vo KV uh edge w d U cone ambient p Pk Ep
  have WS (p : B) : ContDiffOn ℝ ∞ (w∘(A.chart p).symm) (A.chart p).target :=
    (nondegLogBuffer_smooth c).comp_contDiffOn (ES p)
  have T (p : B) (x : SpaceTimeModel) (Y : (actualAxisRepack x).2∈(A.chart p).target)
      (Vx : (A.chart p).symm (actualAxisRepack x).2∈V) :
      let G := (F.nativeSharp s).metricAt 0 p
      let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) d
      0<graphActualClockSquare G θ x ∧
      0<fderiv ℝ θ x (actualAxisRepack.symm (1,C.v p (actualAxisRepack x).2)) := by
    intro G θ
    let E' : SpaceModel→ℝ := ell∘(A.chart p).symm
    obtain ⟨k,kC,e⟩ := c30rTod5_actual_nondeg_log_buffer_clock_is_one_of_its_own_true_time_and_log_radius_covectors
      c d cP E' x (((ES p).contDiffAt ((A.chart p).open_target.mem_nhds Y)).differentiableAt (by simp))
    have P' := cone p x Y Vx k kC
    change fderiv ℝ θ x=fderiv ℝ (c30rTod5TrueComparisonClock (fun y=>k*ell ((A.chart p).symm y)) d) x at e
    refine ⟨?_,?_⟩
    · unfold graphActualClockSquare graphActualClockGradient graphActualClockCovector chartPartial at *
      rw [e]
      exact P'.1
    · rw [e]
      exact P'.2
  have hi (p : B) (P : p∈K) : u p-w p+d≤U0 := by
    have P' := (abs_le.mp (uh p P)).2
    have w0 : 0≤w p := mul_nonneg cP.le (actualNH_regularAbs_pos 1 _ zero_lt_one).le
    change u p-w p+(H+2)≤2*H+2
    linarith only [P',w0]
  have wall (p : B) (P : p∈K\interior K) : ¬0<u p-w p+d := by
    have h := (abs_le.mp (uh p P.1)).2
    have w' : 2*H+3≤w p := by
      calc
        _ = c*R := by dsimp only [R]; field_simp [cP.ne']
        _ ≤ c*|ell p| := mul_le_mul_of_nonneg_left (edge p P) cP.le
        _ ≤ w p := mul_le_mul_of_nonneg_left
          (actualNH_regularAbs_stays_between_abs_and_abs_plus_param 1 (ell p) zero_lt_one).1 cP.le
    change ¬0<u p-w p+(H+2)
    linarith only [h,w']
  have mid : 1≤u p-w p+d := by
    have h := (abs_le.mp (uh p Pk)).1
    have w' : w p≤1 := by
      have z := (actualNH_regularAbs_stays_between_abs_and_abs_plus_param 1 (ell p) zero_lt_one).2
      change c*actualNHRegularAbs 1 (ell p)≤1
      calc
        _≤c*(|ell p|+1) := mul_le_mul_of_nonneg_left z cP.le
        _≤c*2 := mul_le_mul_of_nonneg_left (by linarith only [Ep]) cP.le
        _≤1 := by linarith only [cB]
    change 1≤u p-w p+(H+2)
    linarith only [h,w']
  exact c30rTod5_the_actual_sharp_maximal_graph_uses_its_own_rim_and_a_fixed_receiving_atlas_to_pay_its_interior_measured_angle
    A F s C u w ((nondegLogBuffer_smooth c).continuous.comp ellC) UC WS P Z Lor init
    K V KC Vo KV d a b E L U0 β 1 1 a0 b0 E0 L0 β8 zero_lt_one le_rfl W' T hi
    (fun p P X=>False.elim (wall p P X)) ambient p Pk mid

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_actual_nondeg_log_buffer_clock_is_one_of_its_own_true_time_and_log_radius_covectors
#print axioms EMClassification.Tod4.c30rTod5_the_actual_nondegenerate_log_ratio_wall_gives_a_uniform_interior_angle_in_one_fixed_true_receiving_atlas
