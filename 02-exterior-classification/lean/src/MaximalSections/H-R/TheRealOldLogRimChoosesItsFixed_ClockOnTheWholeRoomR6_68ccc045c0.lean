import Mathlib.Analysis.Calculus.Deriv.Shift
import C30RTod5TheNondegenerateFixedTrueLogRimHasTheUniformOldGraphAngleUsingOnlyOneFiniteOriginalReceivingAtlas

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

def c30rTod5TrueFixedLogarithmicWallHeight (c d r:ℝ):ℝ:=
  c*actualNHRegularAbs 1 (r-d)

theorem c30rTod5_the_true_fixed_logarithmic_wall_smooth (c d:ℝ):
    ContDiff ℝ ∞ (c30rTod5TrueFixedLogarithmicWallHeight c d):=by
  have s:ContDiff ℝ ∞ (fun x:ℝ=>(x-d)^2+(1:ℝ)^2):=
    ((contDiff_id.sub contDiff_const).pow 2).add contDiff_const
  exact contDiff_const.mul (s.sqrt (fun x=>(add_pos_of_nonneg_of_pos (sq_nonneg _) (by norm_num)).ne'))

theorem c30rTod5_the_true_fixed_logarithmic_wall_has_the_exact_actual_real_derivative (c d r:ℝ):
    deriv (c30rTod5TrueFixedLogarithmicWallHeight c d) r=
      c*((r-d)/actualNHRegularAbs 1 (r-d)):=by
  change deriv (fun y:ℝ=>c*actualNHRegularAbs 1 (y-d)) r=_
  rw [deriv_const_mul_field,deriv_comp_sub_const,
    (actualNH_regularAbs_true_first_derivative 1 (r-d) zero_lt_one).deriv]

theorem c30rTod5_the_true_fixed_logarithmic_wall_uses_no_more_than_its_chosen_real_cone_aperture (c d:ℝ)(cp:0≤c)(r:ℝ):
    |deriv (c30rTod5TrueFixedLogarithmicWallHeight c d) r|≤c:=by
  have p:0<actualNHRegularAbs 1 (r-d):=actualNH_regularAbs_pos 1 _ zero_lt_one
  have h:|r-d|≤actualNHRegularAbs 1 (r-d):=
    (actualNH_regularAbs_stays_between_abs_and_abs_plus_param 1 (r-d) zero_lt_one).1
  rw [c30rTod5_the_true_fixed_logarithmic_wall_has_the_exact_actual_real_derivative,
    abs_mul,abs_of_nonneg cp,abs_div,abs_of_pos p]
  exact mul_le_of_le_one_right cp ((div_le_one p).mpr h)

universe uCarrier

/-- The original nondegenerate-end argument does not require
rescaled graph heights to tend to zero. For an arbitrary finite
uniform height bound H, the real logarithmic observer cuts off
both artificial edges at fixed log-ratio R, while staying at
least one on the central ratio slab. The closed graph's own
weighted inequality therefore supplies the entire inner angle
bound without an angle supplied on the outer artificial edges. -/
theorem c30rTod5_the_old_graph_gets_one_true_uniform_rim_angle_from_a_fixed_slab_width_chosen_before_its_finite_ambient_prices
    (c H R : ℝ) (cP : 0<c) (cB : c≤1/2) (H0 : 0≤H) (wide : 2*H+3≤c*R)
    (a b E L : ℝ) (a0 : 0≤a) (b0 : 0≤b) (E0 : 0≤E) (L0 : 0<L) :
    ∃ M≥1,
      ∀ {B : Type uCarrier} [TopologicalSpace B] [T2Space B] [CompactSpace B] [PreconnectedSpace B] [Nonempty B]
        [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B],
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
      let w := fun p=>c30rTod5TrueFixedLogarithmicWallHeight c 0 (ell p)
      let d := H+2
      let U := (F.nativeSharp s).registerSameHeight 0 u (fun p=>(UC p).of_le (by simp)) P
      (∀ p x,(actualAxisRepack x).2∈(A.chart p).target→
        (A.chart p).symm (actualAxisRepack x).2∈V→
        let G := (F.nativeSharp s).metricAt 0 p
        let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) d
        0<graphActualClockSquare G θ x ∧
        0<fderiv ℝ θ x (actualAxisRepack.symm (1,C.v p (actualAxisRepack x).2))) →
      (∀ x∈interior K,∃p,x∈(A.chart p).source ∧
        let y := A.chart p x
        let G := (F.nativeSharp s).metricAt 0 p
        let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) d
        let h := (u:B→ℝ)∘(A.chart p).symm
        C30RLead14OriginalWeightedReserve G θ (actualGraphTiltedRepackImmersion h y) a b E L) →
      ∀ p∈K,|ell p|≤1→U.writtenFixedComparisonAngle w p (A.chart p p)∈Icc 1 M := by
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
  refine ⟨M,M1,?_⟩
  intro B _ _ _ _ _ _ _ A F s C u ell ellC UC ES P Z Lor init K V KC Vo KV uh edge w d U T ambient p Pk Ep
  have WS (p : B) : ContDiffOn ℝ ∞ (w∘(A.chart p).symm) (A.chart p).target :=
    (c30rTod5_the_true_fixed_logarithmic_wall_smooth c 0).comp_contDiffOn (ES p)
  have hi (p : B) (P : p∈K) : u p-w p+d≤U0 := by
    have P' := (abs_le.mp (uh p P)).2
    have w0 : 0≤w p := mul_nonneg cP.le (actualNH_regularAbs_pos 1 _ zero_lt_one).le
    change u p-w p+(H+2)≤2*H+2
    linarith only [P',w0]
  have wall (p : B) (P : p∈K\interior K) : ¬0<u p-w p+d := by
    have h := (abs_le.mp (uh p P.1)).2
    have w' : 2*H+3≤w p := by
      calc
        _ ≤ c*R := wide
        _ ≤ c*|ell p| := mul_le_mul_of_nonneg_left (edge p P) cP.le
        _ ≤ w p := by
          change c*|ell p|≤c*actualNHRegularAbs 1 (ell p-0)
          rw [sub_zero]
          exact mul_le_mul_of_nonneg_left
            (actualNH_regularAbs_stays_between_abs_and_abs_plus_param 1 (ell p) zero_lt_one).1 cP.le
    change ¬0<u p-w p+(H+2)
    linarith only [h,w']
  have mid : 1≤u p-w p+d := by
    have h := (abs_le.mp (uh p Pk)).1
    have w' : w p≤1 := by
      have z := (actualNH_regularAbs_stays_between_abs_and_abs_plus_param 1 (ell p) zero_lt_one).2
      change c*actualNHRegularAbs 1 (ell p-0)≤1
      rw [sub_zero]
      calc
        _≤c*(|ell p|+1) := mul_le_mul_of_nonneg_left z cP.le
        _≤c*2 := mul_le_mul_of_nonneg_left (by linarith only [Ep]) cP.le
        _≤1 := by linarith only [cB]
    change 1≤u p-w p+(H+2)
    linarith only [h,w']
  exact c30rTod5_the_actual_sharp_maximal_graph_uses_its_own_rim_and_a_fixed_receiving_atlas_to_pay_its_interior_measured_angle
    A F s C u w ((c30rTod5_the_true_fixed_logarithmic_wall_smooth c 0).continuous.comp ellC) UC WS P Z Lor init
    K V KC Vo KV d a b E L U0 β 1 1 a0 b0 E0 L0 β8 zero_lt_one le_rfl W' T hi
    (fun p P X=>False.elim (wall p P X)) ambient p Pk mid

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_old_graph_gets_one_true_uniform_rim_angle_from_a_fixed_slab_width_chosen_before_its_finite_ambient_prices
