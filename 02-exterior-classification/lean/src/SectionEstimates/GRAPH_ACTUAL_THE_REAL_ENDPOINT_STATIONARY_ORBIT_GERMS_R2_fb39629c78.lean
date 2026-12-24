import TOD2_WEDGE_ACTUAL_STATIONARY_TEMPORAL_AVERAGE_DERIVATIVE_R3
import Mathlib.Topology.Instances.Real.Lemmas

open Set Filter Function Metric MeasureTheory Topology
open scoped Topology Interval
namespace EMClassification.Tod4
noncomputable section

private theorem actualGraph_a_short_forward_or_backward_endpoint_interval_stays_in_its_native_open_gap
    (x s r : ℝ) (small : |s|<r) :
    uIcc x (x+s)⊆ball x r := by
  intro t T
  rw [mem_ball,Real.dist_eq,abs_lt]
  obtain ⟨lo,hi⟩ := abs_lt.mp small
  by_cases hs : 0≤s
  · rw [uIcc_of_le (le_add_of_nonneg_right hs)] at T
    constructor <;> linarith only [lo,hi,T.1,T.2,hs]
  · have h := le_of_not_ge hs
    rw [uIcc_of_ge (add_le_of_nonpos_right h)] at T
    constructor <;> linarith only [lo,hi,T.1,T.2,h]

/-- The actual cutoff is zero and one on neighborhoods of the two
real endpoints, with the angular label allowed to vary. Consequently
the difference of the two true compact integrals is exactly the
elapsed stationary time on a whole product germ, not merely its
first-order expansion on one preselected orbit. -/
theorem actualGraph_true_stationary_average_is_exactly_affine_near_the_same_cut_when_its_real_end_caps_are_flat
    {Q : Type*} [TopologicalSpace Q]
    (A : ℝ×Q→ℝ) (AC : Continuous A) (R : ℝ) (q : Q)
    (low : A=ᶠ[𝓝 ((-R),q)](fun _=>0))
    (high : A=ᶠ[𝓝 (R,q)](fun _=>1)) :
    (fun p : ℝ×Q=>∫ t in -R..R,A (t+p.1,p.2)) =ᶠ[𝓝 ((0:ℝ),q)]
      (fun p : ℝ×Q=>p.1+∫ t in -R..R,A (t,p.2)) := by
  have L : {p : ℝ×Q | A p=0}∈𝓝 ((-R),q) := low
  have U : {p : ℝ×Q | A p=1}∈𝓝 (R,q) := high
  obtain ⟨S,S₀,V,V₀,Ls⟩ := mem_nhds_prod_iff.mp L
  obtain ⟨T,T₀,W,W₀,Us⟩ := mem_nhds_prod_iff.mp U
  obtain ⟨l,l₀,il⟩ := Metric.mem_nhds_iff.mp S₀
  obtain ⟨r,r₀,ir⟩ := Metric.mem_nhds_iff.mp T₀
  let ε := min l r
  have ε0 : 0<ε := lt_min l₀ r₀
  have E : ball (0:ℝ) ε ×ˢ (V∩W)∈𝓝 ((0:ℝ),q) :=
    mem_nhds_prod_iff.mpr ⟨ball 0 ε,ball_mem_nhds _ ε0,V∩W,inter_mem V₀ W₀,Subset.refl _⟩
  filter_upwards [E] with p P
  have s : |p.1|<ε := by simpa only [mem_ball,Real.dist_eq,sub_zero] using P.1
  have sl : |p.1|<l := s.trans_le (min_le_left _ _)
  have sr : |p.1|<r := s.trans_le (min_le_right _ _)
  let f := fun t : ℝ=>A (t,p.2)
  have fc : Continuous f := AC.comp (continuous_id.prodMk continuous_const)
  have lowE : ∫ t in -R..(-R+p.1),f t=0 := by
    calc
      (∫ t in -R..(-R+p.1),f t)=(∫ _ in -R..(-R+p.1),(0:ℝ)) := by
        apply intervalIntegral.integral_congr
        intro t T
        exact Ls ⟨il (actualGraph_a_short_forward_or_backward_endpoint_interval_stays_in_its_native_open_gap (-R) p.1 l sl T),P.2.1⟩
      _=0 := by simp
  have highE : ∫ t in R..(R+p.1),f t=p.1 := by
    calc
      (∫ t in R..(R+p.1),f t)=(∫ _ in R..(R+p.1),(1:ℝ)) := by
        apply intervalIntegral.integral_congr
        intro t T
        exact Us ⟨ir (actualGraph_a_short_forward_or_backward_endpoint_interval_stays_in_its_native_open_gap R p.1 r sr T),P.2.2⟩
      _=p.1 := by simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one]; ring
  have plus := intervalIntegral.integral_add_adjacent_intervals
    (fc.intervalIntegrable (μ:=volume) (-R) R) (fc.intervalIntegrable (μ:=volume) R (R+p.1))
  have minus := intervalIntegral.integral_add_adjacent_intervals
    (fc.intervalIntegrable (μ:=volume) (-R) (-R+p.1)) (fc.intervalIntegrable (μ:=volume) (-R+p.1) (R+p.1))
  change (∫ t in -R..R,f (t+p.1))=p.1+∫ t in -R..R,f t
  rw [intervalIntegral.integral_comp_add_right]
  rw [lowE,zero_add] at minus
  rw [highE] at plus
  linarith only [plus,minus]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_true_stationary_average_is_exactly_affine_near_the_same_cut_when_its_real_end_caps_are_flat
