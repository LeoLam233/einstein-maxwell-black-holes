import TOD4_S1_ACTUAL_TRUE_CONORMAL_STRICT_ON_NEARBY_FUTURE_CONES_R3
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Strict crossing at an actual contact does not require a
velocity at either endpoint of a physical TimelikePiece.
One uses the same local time covector on the interior, and only
the actual path continuity on its genuine closed interval. -/
theorem actualS1_same_oriented_clock_crosses_using_only_interior_derivative
    (f : ℝ→ℝ) (a b q : ℝ) (Q : q∈Icc a b)
    (C : ∀ᶠ t in 𝓝 q,t∈Icc a b→ContinuousWithinAt f (Icc a b) t) (F : f q=0)
    (P : ∀ᶠ t in 𝓝 q,t∈Ioo a b→∃ d>0,HasDerivAt f d t) :
    (∀ᶠ t in 𝓝[<] q,t∈Icc a b→f t<0) ∧
    (∀ᶠ t in 𝓝[>] q,t∈Icc a b→0<f t) := by
  obtain ⟨ε,ε0,H⟩ := Metric.mem_nhds_iff.mp (C.and P)
  have gap (u v : ℝ) (U : u∈Icc a b) (V : v∈Icc a b) (L : u<v)
      (uε : u∈ball q ε) (vε : v∈ball q ε) : f u<f v := by
    have inc : Icc u v⊆Icc a b := fun _ T=>⟨U.1.trans T.1,T.2.trans V.2⟩
    have near : Icc u v⊆ball q ε := by
      rw [←segment_eq_Icc L.le]
      exact (convex_ball q ε).segment_subset uε vε
    have diff (t : ℝ) (T : t∈Ioo u v) : ∃ d>0,HasDerivAt f d t :=
      (H (near (Ioo_subset_Icc_self T))).2 ⟨U.1.trans_lt T.1,T.2.trans_le V.2⟩
    have c : ContinuousOn f (Icc u v) := fun t T=>((H (near T)).1 (inc T)).mono inc
    obtain ⟨t,T,D⟩ := exists_deriv_eq_slope f L c
      (fun t T=>(diff t T).choose_spec.2.differentiableAt.differentiableWithinAt)
    obtain ⟨d,d0,der⟩ := diff t T
    rw [der.deriv] at D
    have R := mul_pos d0 (sub_pos.mpr L)
    rw [D,div_mul_cancel₀ _ (sub_pos.mpr L).ne'] at R
    exact sub_pos.mp R
  have J : ∀ᶠ t in 𝓝 q,t∈ball q ε := isOpen_ball.eventually_mem (mem_ball_self ε0)
  refine ⟨?_,?_⟩
  · have T : ∀ᶠ t in 𝓝[<] q,t<q := self_mem_nhdsWithin
    filter_upwards [T,J.filter_mono nhdsWithin_le_nhds] with t T N A
    have G := gap t q A Q T N (mem_ball_self ε0)
    rwa [F] at G
  · have T : ∀ᶠ t in 𝓝[>] q,q<t := self_mem_nhdsWithin
    filter_upwards [T,J.filter_mono nhdsWithin_le_nhds] with t T N A
    have G := gap q t Q A T (mem_ball_self ε0) N
    rwa [F] at G

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_oriented_clock_crosses_using_only_interior_derivative