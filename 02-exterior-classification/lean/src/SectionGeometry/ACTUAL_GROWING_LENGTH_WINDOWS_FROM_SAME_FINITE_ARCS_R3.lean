import TOD4_S1_ACTUAL_CAUSAL_ARC_HALF_LINE_FROM_SAME_WINDOWS

open Set Filter Function Metric TopologicalSpace
open scoped Topology BoundedContinuousFunction
namespace EMClassification.Tod4
noncomputable section

/-- A genuine finite arc is extended only by holding its actual
endpoints fixed. The clock clamp has unit Lipschitz constant
and agrees literally with every original parameter. -/
def actualS1FiniteArcClockClamp (d : ℝ) (d0 : 0≤d) (t : ℝ) : Icc (0:ℝ) d :=
  ⟨min d (max 0 t),le_min d0 (le_max_left _ _),min_le_left _ _⟩

theorem actualS1_finite_arc_clock_clamp_same_if_inside
    (d : ℝ) (d0 : 0≤d) (t : ℝ) (h : t∈Icc (0:ℝ) d) :
    actualS1FiniteArcClockClamp d d0 t=⟨t,h⟩ := by
  apply Subtype.ext
  change min d (max 0 t)=t
  rw [max_eq_right h.1,min_eq_right h.2]

theorem actualS1_finite_arc_clock_clamp_lipschitz
    (d : ℝ) (d0 : 0≤d) : LipschitzWith 1 (actualS1FiniteArcClockClamp d d0) := by
  have maxCost (s t : ℝ) (st : s≤t) : max 0 t-max 0 s≤t-s := by
    by_cases p : 0≤s
    · rw [max_eq_right p,max_eq_right (p.trans st)]
    · rw [max_eq_left (le_of_not_ge p)]
      by_cases q : 0≤t
      · rw [max_eq_right q,sub_zero]; linarith only [le_of_not_ge p]
      · rw [max_eq_left (le_of_not_ge q),sub_self]; exact sub_nonneg.mpr st
  have minCost (s t : ℝ) (st : s≤t) : min d t-min d s≤t-s := by
    by_cases p : d≤s
    · rw [min_eq_left p,min_eq_left (p.trans st),sub_self]; exact sub_nonneg.mpr st
    · rw [min_eq_right (le_of_not_ge p)]
      by_cases q : d≤t
      · rw [min_eq_left q]; exact sub_le_sub_right q s
      · rw [min_eq_right (le_of_not_ge q)]
  have mono : Monotone (fun s : ℝ=>min d (max 0 s)) := fun a b H=>min_le_min le_rfl (max_le_max le_rfl H)
  have B (s t : ℝ) (st : s≤t) :
      dist (actualS1FiniteArcClockClamp d d0 t) (actualS1FiniteArcClockClamp d d0 s)≤dist t s := by
    change dist (min d (max 0 t)) (min d (max 0 s))≤dist t s
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (mono st)),abs_of_nonneg (sub_nonneg.mpr st)]
    exact (minCost (max 0 s) (max 0 t) (max_le_max le_rfl st)).trans (maxCost s t st)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [NNReal.coe_one,one_mul]
  rcases le_total s t with H|H
  · simpa only [dist_comm] using B s t H
  · exact B t s H

/-- Arzelà–Ascoli windows come from one and the same original
long finite arc in each row. A constant endpoint extension is
used only beyond the finite original length and disappears
on every fixed window of the chosen common subsequence. -/
theorem actualS1_finite_arcs_growing_length_give_one_physical_half_line
    {Y : Type*} [MetricSpace Y] (K₀ : Set Y) (Kc : IsCompact K₀)
    (d : ℕ→ℝ) (D : ∀ n : ℕ,(n:ℝ)≤d n)
    (γ : ∀ n,Icc (0:ℝ) (d n)→Y) (C : NNReal)
    (L : ∀ n,LipschitzWith C (γ n)) (inside : ∀ n t,γ n t∈K₀)
    (K : ℕ→Set Y) (Kclosed : ∀ k,IsClosed (K k))
    (eventual : ∀ k,∀ᶠ n in atTop,∀ t,γ n t∈K k) :
    let ext := fun n t=>γ n (actualS1FiniteArcClockClamp (d n) (le_trans (Nat.cast_nonneg n) (D n)) t)
    ∃ b : Ici (0:ℝ)→Y,∃ φ : ℕ→ℕ,StrictMono φ ∧ LipschitzWith C b ∧
      (∀ t,b t∈K₀∩⋂ k,K k) ∧ ∀ j : ℕ,
      ∃ v : Icc (0:ℝ) (j:ℝ)→ᵇY,
        (∀ t,v t=b ⟨t.val,t.property.1⟩) ∧
        ∀ ε>0,∀ᶠ n in atTop,∀ t : Icc (0:ℝ) (j:ℝ),dist (ext (φ n) t.val) (v t)<ε := by
  intro ext
  have extL (n : ℕ) : LipschitzWith C (ext n) := by
    have S := (L n).comp (actualS1_finite_arc_clock_clamp_lipschitz
      (d n) (le_trans (Nat.cast_nonneg n) (D n)))
    have E : ext n = γ n ∘ actualS1FiniteArcClockClamp (d n)
        (le_trans (Nat.cast_nonneg n) (D n)) := by
      funext t
      rfl
    rw [E]
    simpa only [mul_one] using S
  have Db (n j : ℕ) (s t : Icc (0:ℝ) (j:ℝ)) :
      dist (ext n s.val) (ext n t.val)≤(C:ℝ)*(j:ℝ) := by
    have R : dist s.val t.val≤(j:ℝ) := by
      rw [Real.dist_eq,abs_le]
      exact ⟨by linarith only [s.property.1,t.property.2],by linarith only [s.property.2,t.property.1]⟩
    exact ((extL n).dist_le_mul s.val t.val).trans (mul_le_mul_of_nonneg_left R C.coe_nonneg)
  let w := fun n (j : ℕ)=>BoundedContinuousFunction.mkOfBound
    (⟨ext n∘Subtype.val,(extL n).continuous.comp continuous_subtype_val⟩ : C(Icc (0:ℝ) (j:ℝ),Y))
    ((C:ℝ)*(j:ℝ)) (Db n j)
  have WL (n j : ℕ) : LipschitzWith C (w n j) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    exact (extL n).dist_le_mul s.val t.val
  obtain ⟨b,φ,M,B,rest,all⟩ := actualS1_actual_same_window_limits_glue_one_half_line
    K₀ Kc ext w C WL (fun _ _ _=>rfl) (fun n _ t=>inside n _)
    K Kclosed (fun k j=>(eventual k).mono (fun n N t=>N _))
  refine ⟨b,φ,M,B,rest,fun j=>?_⟩
  obtain ⟨v,T,E⟩ := all j
  refine ⟨v,E,fun ε ε0=>?_⟩
  filter_upwards [T.eventually (ball_mem_nhds v ε0)] with n N t
  have V := (BoundedContinuousFunction.lipschitz_eval_const t).dist_le_mul (w (φ n) j) v
  rw [NNReal.coe_one,one_mul] at V
  exact V.trans_lt (mem_ball.mp N)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_finite_arc_clock_clamp_same_if_inside
#print axioms EMClassification.Tod4.actualS1_finite_arc_clock_clamp_lipschitz
#print axioms EMClassification.Tod4.actualS1_finite_arcs_growing_length_give_one_physical_half_line