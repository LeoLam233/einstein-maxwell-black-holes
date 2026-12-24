import C30RTod5OneOriginalPhysicalZoomReadsAllActualLateExtremeRoofsOnTheirBufferedUncutDepthWindowsAndTheirSameGaussianEvents
import C30RTod6EveryBoundedDepthWindowOfOneTrueOriginalEndIsWhollyRetainedAtAllAnglesOutsideAllClosedFillingSwitchesOnEverySufficientlyLateCut

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

def c30rTod5TrueExtremeFixedScaleLogWindow (ε:ℝ):Set ℝ:=
  Ioo (-Real.log (5*ε)) (-Real.log (ε/5))

theorem c30rTod5_the_true_fixed_extreme_log_window_is_open_and_contains_the_entire_closed_ratio_window
    (ε:ℝ)(ep:0<ε):
    IsOpen (c30rTod5TrueExtremeFixedScaleLogWindow ε) ∧
    ∀x∈Icc (1/4:ℝ) 4,-Real.log (ε*x)∈c30rTod5TrueExtremeFixedScaleLogWindow ε:=by
  refine ⟨isOpen_Ioo,?_⟩
  intro x hx
  have x0:0<x:=(by norm_num : (0:ℝ)<1/4).trans_le hx.1
  have lower:ε/5<ε*x:=by
    rw [div_eq_mul_inv]
    exact mul_lt_mul_of_pos_left ((by norm_num : ((5:ℝ)⁻¹)<1/4).trans_le hx.1) ep
  have upper:ε*x<5*ε:=by
    rw [mul_comm 5 ε]
    exact mul_lt_mul_of_pos_left (hx.2.trans_lt (by norm_num)) ep
  exact ⟨neg_lt_neg (Real.log_lt_log (mul_pos ep x0) upper),
    neg_lt_neg (Real.log_lt_log (div_pos ep (by norm_num)) lower)⟩

/-- Choose the physical extreme radius first. Its whole open logarithmic
buffer, including all the angular feet of its normalized ratio window,
then lies in the one original positive page of every sufficiently late
double. In particular, the page used by the local Gaussian read is the
same P used to measure the native comparison core. -/
theorem c30rTod5_the_whole_fixed_extreme_depth_buffer_is_eventually_in_the_same_true_positive_page_before_any_actual_native_root
    {Q I:Type*}[TopologicalSpace Q]{D:ℕ→Type*}[∀n,TopologicalSpace (D n)]
    {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(start base reference:I→ℝ)(i:I)
    (target:(e i).target=Ioi (base i)×ˢ(univ:Set (Y i)))
    (sep:Pairwise (Disjoint on (fun i=>(e i).source)))
    (n₀:ℕ)(P:∀n, n₀≤n→OpenPartialHomeomorph Q (D n))
    (native:∀n (hn:n₀≤n) q,(∀j,q∈(e j).source→(e j q).1<max (start j) (max (base j) (reference j))+(n:ℝ)+1)→q∈(P n hn).source)
    (floor:ℝ)(buf:ℝ)(bp:0<buf):
    ∃δ>0,δ≤buf∧∀ε∈Ioo (0:ℝ) δ,
      let U:=c30rTod5TrueExtremeFixedScaleLogWindow ε
      IsOpen U ∧ U⊆Ioi (max (start i) floor) ∧
      (∀x∈Icc (1/4:ℝ) 4,-Real.log (ε*x)∈U) ∧
      ∃N≥n₀,∀n≥N,∀hn:n₀≤n,∀d∈U,∀y:Y i,
        (d,y)∈(e i).target ∧ (e i).symm (d,y)∈(P n hn).source ∧
        (e i) ((e i).symm (d,y))=(d,y):=by
  let h:=max (base i) (max (start i) floor)
  let δ:=min buf (Real.exp (-h)/5)
  have δp:0<δ:=lt_min bp (div_pos (Real.exp_pos _) (by norm_num))
  refine ⟨δ,δp,min_le_left _ _,?_⟩
  intro ε ep U
  have lo:h< -Real.log (5*ε):=by
    have hε:ε<Real.exp (-h)/5:=ep.2.trans_le (min_le_right _ _)
    have ht:5*ε<Real.exp (-h):=by
      rw [mul_comm];exact (lt_div_iff₀ (by norm_num : (0:ℝ)<5)).mp hε
    have H:=Real.log_lt_log (mul_pos (by norm_num) ep.1) ht
    rw [Real.log_exp] at H
    linarith only [H]
  have low:U⊆Ioi h:=fun d hd=>lo.trans hd.1
  obtain ⟨uo,ratio⟩:=c30rTod5_the_true_fixed_extreme_log_window_is_open_and_contains_the_entire_closed_ratio_window ε ep.1
  obtain ⟨N,late⟩:=C30RSeatEnds.c30rTod6_any_fixed_real_log_depth_band_is_below_every_later_native_cut_with_one_common_index_for_all_of_its_original_angles
    (start i) (base i) (reference i) (-Real.log (ε/5))
  have deep:U⊆Ioi (max (start i) floor):=by
    intro d hd
    change max (start i) floor<d
    have lb:h<d:=low hd
    exact (le_max_right (base i) (max (start i) floor)).trans_lt lb
  refine ⟨uo,deep,ratio,max N n₀,le_max_right _ _,?_⟩
  intro n hn h₀ d hd y
  have dt:(d,y)∈(e i).target:=by
    rw [target]
    have h₁:base i<d:=(le_max_left (base i) (max (start i) floor)).trans_lt (low hd)
    exact ⟨mem_Ioi.mpr h₁,mem_univ _⟩
  let z:=(e i).symm (d,y)
  have zi:z∈(e i).source:=(e i).map_target dt
  have zr:(e i) z=(d,y):=(e i).right_inv dt
  refine ⟨dt,native n h₀ z ?_,zr⟩
  intro j zj
  have eq:j=i:=by
    by_contra bad
    exact Set.disjoint_left.mp (sep bad) zj zi
  subst j
  rw [zr]
  exact late n ((le_max_left _ _).trans hn) d hd.2.le

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_whole_fixed_extreme_depth_buffer_is_eventually_in_the_same_true_positive_page_before_any_actual_native_root
