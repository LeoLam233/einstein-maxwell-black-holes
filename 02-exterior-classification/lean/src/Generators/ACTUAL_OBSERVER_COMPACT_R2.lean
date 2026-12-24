import TOD6_HORIZON_GENERATOR_ACTUAL_OBSERVER_WEIGHTED_SMOOTH
import TOD6_HORIZON_GENERATOR_ACTUAL_FUTURE_OBSERVER_MIX_R2

open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem horizon_generator_smooth_actual_observer_on_compact {K : Set M} (hK : IsCompact K) :
    ∃ W : (x : M) → TVec x,
      (∀ x ∈ K, FutureTimelike H.g H.timeDirection x (W x)) ∧
      ∀ q : M, ∀ z ∈ (extChartAt STModel q).target,
        ContDiffAt ℝ ∞
           (fun y => chartForward q ((extChartAt STModel q).symm y)
                        (W ((extChartAt STModel q).symm y))) z := by
  classical
  choose v O hO hp hsub hF using fun p : K => H.horizon_generator_local_observer_joint_supply p.val
  obtain ⟨w,N,hw,hOne⟩ := H.actualCompact_partition hK O hO hp
  let W (x : M) : TVec x := ∑ p ∈ N, w p x • chartBackward p.val x (v p)
  refine ⟨W,?_,?_⟩
  · intro x hx
    let V : K → TVec x := fun p =>
      if x ∈ O p then chartBackward p.val x (v p) else H.timeDirection x
    have hV (p : K) (_hp : p ∈ N) : FutureTimelike H.g H.timeDirection x (V p) := by
      by_cases h : x ∈ O p
      · simpa only [V,ite_eq_left h] using hF p x h
      · simpa only [V,ite_eq_right h] using
          (show FutureTimelike H.g H.timeDirection x (H.timeDirection x) from
            ⟨H.timelike_direction x,H.timelike_direction x⟩)
    have hPos : ∃ p ∈ N, 0 < w p x := by
      by_contra! h
      have hZ : ∑ p ∈ N, w p x = 0 :=
        Finset.sum_eq_zero fun p hp => le_antisymm (h p hp) ((hw p hp).2.2.2 x)
      have hf : (1:ℝ) = 0 := (hOne x hx).symm.trans hZ
      norm_num at hf
    have hMix := horizon_actual_future_observer_finite_positive_mix
      H.g H.lorentz H.timeDirection x (H.timelike_direction x) N (fun p => w p x) V
      (fun p hp => (hw p hp).2.2.2 x) hPos hV
    have hes : (∑ p ∈ N, w p x • V p) = W x := by
      apply Finset.sum_congr rfl
      intro p hp
      by_cases h : x ∈ O p
      · simp only [V,ite_eq_left h]
      · have hS : x ∉ tsupport (w p) := fun hx => h ((hw p hp).2.2.1 hx)
        have hz := (notMem_tsupport_iff_eventuallyEq.mp hS).eq_of_nhds
        change w p x = 0 at hz
        simp only [hz,zero_smul]
    rwa [hes] at hMix
  · intro q z hz
    let e := extChartAt STModel q
    let f := fun (p : K) y => w p (e.symm y) •
      chartForward q (e.symm y) (chartBackward p.val (e.symm y) (v p))
    have he : (fun y => chartForward q (e.symm y) (W (e.symm y))) =
        (fun y => ∑ p ∈ N, f p y) := by
      funext y
      simp only [W,f,map_sum,map_smul]
    rw [he]
    have hEach (p : K) (hp : p ∈ N) : ContDiffAt ℝ ∞ (f p) z :=
      H.horizon_generator_weighted_observer_written_smooth p.val q (v p) (w p)
        (hw p hp).1 ((hw p hp).2.2.1.trans (hsub p)) hz
    apply ContDiffAt.sum
    exact hEach

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.horizon_generator_smooth_actual_observer_on_compact