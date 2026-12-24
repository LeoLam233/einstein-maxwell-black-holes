import TOD4_TOD5_S1_ACTUAL_THE_SAME_TRUE_CLOSED_SCREEN_STAYS_LIPSCHITZ_AFTER_ITS_SIGNED_CLOCK_AND_CUTOFF_DEFORMATION_R6
import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_LOCAL_SMOOTHING_ROOM_OWNS_ITS_CLOSED_HEIGHT_CLOCK_AND_GENUINE_PRODUCT_PRICES_R2
import TOD4_TOD5_S1_ACTUAL_THE_UNCHANGED_TRUE_NATIVE_PRODUCT_METRIC_RETAINS_BOTH_ACTUAL_PHYSICAL_SLOTS_AND_ITS_INVERSE_DERIVATIVE

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology ContDiff
noncomputable section

/-- Smoothness of the correction over the original closed
graph does not need smoothness of the old height there.
Only the compact product clock and spatial cutoff are used.
On the retained true annulus the old height is smooth too,
so the very same evaluated correction has a smooth germ. -/
theorem actualS1_one_true_compact_clock_and_native_cutoff_pay_the_moved_lipschitz_and_actual_smooth_annular_germs
    (u χ : SpaceModel→ℝ) (τ : ActualS1NativeProductModel→ℝ)
    (g : ActualS1NativeProductModel→ActualS1NativeProductMetric)
    (Y V A : Set SpaceModel) (K : Set ActualS1NativeProductModel)
    (R : ActualS1NativePreSmoothingRoom u τ g Y V K)
    (KC : IsCompact K) (KV : Convex ℝ K)
    (χS : ∀ q∈K,ContDiffAt ℝ ∞ χ q.2) (τS : ∀ q∈K,ContDiffAt ℝ ∞ τ q)
    (AY : A⊆Y) (uS : ∀ x∈A,ContDiffAt ℝ ∞ u x) (a : ℝ) :
    (∃ B : NNReal,∀ ε : ℝ,∃ L : NNReal,
       L=R.L+(Real.toNNReal |ε|)*B*(R.L+1) ∧
       LipschitzOnWith L (fun x=>u x-ε*(χ x*Real.sinh (a*τ (u x,x)))) Y) ∧
    ∀ x∈A,ContDiffAt ℝ ∞ (fun y=> -(χ y*Real.sinh (a*τ (u y,y)))) x := by
  let d (q : ActualS1NativeProductModel) := -(χ q.2*Real.sinh (a*τ q))
  have sinhS : ContDiff ℝ ∞ Real.sinh := by
    have Q : ContDiff ℝ ∞ (fun x : ℝ=>(Real.exp x-Real.exp (-x))/2) :=
      (Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_id.neg)).div_const 2
    convert Q using 1
    funext x
    exact Real.sinh_eq x
  have C (q : ActualS1NativeProductModel) (Q : q∈K) : ContDiffAt ℝ ∞ d q :=
    (((χS q Q).comp q contDiffAt_snd).mul
      (sinhS.contDiffAt.comp q (contDiffAt_const.mul (τS q Q)))).neg
  have Z (x : SpaceModel) (X : x∈Y) : (u x,x)∈K :=
    R.buffer x X (u x) (by simpa only [sub_self,abs_zero] using R.tube_pos.le)
  obtain ⟨B,price⟩ :=
    actualS1_the_original_closed_lipschitz_screen_retains_its_lipschitz_price_after_any_single_smooth_native_displacement
      Y u R.L R.uLip K KC KV Z d C
  refine ⟨⟨B,?_⟩,?_⟩
  · intro ε
    refine ⟨_,rfl,?_⟩
    have eq : (fun x=>u x+ε*d (u x,x))=(fun x=>u x-ε*(χ x*Real.sinh (a*τ (u x,x)))) := by
      funext x
      dsimp only [d]
      ring
    exact eq ▸ price ε
  · intro x X
    have h : ContDiffAt ℝ ∞ (fun y : SpaceModel=>(u y,y)) x := (uS x X).prodMk contDiffAt_id
    have exactG : ContDiffAt ℝ ∞ (d∘(fun y : SpaceModel=>(u y,y))) x :=
      ContDiffAt.comp (g := d) (f := fun y : SpaceModel=>(u y,y)) x (C (u x,x) (Z x (AY X))) h
    exact exactG

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_one_true_compact_clock_and_native_cutoff_pay_the_moved_lipschitz_and_actual_smooth_annular_germs
