import TOD4_S1_ACTUAL_NATIVE_UNIT_CURVE_SAME_FINITE_OBSERVATION_SPEED
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Function Metric TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.Tod4
noncomputable section

theorem actualS1_unit_observation_GLue_same_Lipschitz_price_across_true_junction
    {Y : Type*} [PseudoMetricSpace Y] (f : ℝ→Y) (C : NNReal) (a b c : ℝ) (ab : a≤b) (bc : b≤c)
    (A : LipschitzOnWith C f (Icc a b)) (B : LipschitzOnWith C f (Icc b c)) :
    LipschitzOnWith C f (Icc a c) := by
  have low (s t : ℝ) (S : s∈Icc a c) (T : t∈Icc a c) (st : s≤t) :
      dist (f s) (f t)≤(C:ℝ)*dist s t := by
    by_cases l : t≤b
    · exact A.dist_le_mul s ⟨S.1,st.trans l⟩ t ⟨T.1,l⟩
    · by_cases r : b≤s
      · exact B.dist_le_mul s ⟨r,S.2⟩ t ⟨r.trans st,T.2⟩
      · have sb : s≤b := le_of_not_ge r
        have bt : b≤t := (lt_of_not_ge l).le
        have split : dist s b+dist b t=dist s t := by
          simp only [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr sb),
            abs_of_nonpos (sub_nonpos.mpr bt),abs_of_nonpos (sub_nonpos.mpr st)]
          ring
        calc
          _≤dist (f s) (f b)+dist (f b) (f t) := dist_triangle _ _ _
          _≤(C:ℝ)*dist s b+(C:ℝ)*dist b t :=
            add_le_add (A.dist_le_mul s ⟨S.1,sb⟩ b ⟨ab,le_rfl⟩)
              (B.dist_le_mul b ⟨le_rfl,bc⟩ t ⟨bt,T.2⟩)
          _=_ := by rw [←mul_add,split]
  apply LipschitzOnWith.of_dist_le_mul
  intro s S t T
  rcases le_total s t with L|L
  · exact low s t S T L
  · simpa only [dist_comm] using low t s T S L

/-- Arbitrarily many true junctions do not accumulate a larger
Lipschitz price: one physical derivative bound controls the entire
finite trajectory with its own actual length parameter. -/
theorem actualS1_unit_observation_glues_same_price_for_every_finite_word
    {Y : Type*} [PseudoMetricSpace Y] (f : ℝ→Y) (C : NNReal) (t : ℕ→ℝ)
    (M : Monotone t) (n : ℕ)
    (L : ∀ j<n,LipschitzOnWith C f (Icc (t j) (t (j+1)))) :
    LipschitzOnWith C f (Icc (t 0) (t n)) := by
  induction n with
  | zero =>
    apply LipschitzOnWith.of_dist_le_mul
    intro a A b B
    rw [Icc_self,mem_singleton_iff] at A B
    rw [A,B,dist_self,dist_self,mul_zero]
  | succ n ih =>
    exact actualS1_unit_observation_GLue_same_Lipschitz_price_across_true_junction
      f C (t 0) (t n) (t (n+1)) (M (Nat.zero_le n)) (M (Nat.le_succ n))
      (ih (fun j h=>L j (h.trans n.lt_succ_self))) (L n n.lt_succ_self)

end
end EMClassification.Tod4

namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The actual common compact observation has a common Lipschitz
constant on each whole widened unit-speed word, not just on each
component leg. At a junction the two smooth continuations need
not have the same derivative. -/
theorem ClassificationInput.actualS1_same_compact_finite_unit_word_has_one_observation_Lipschitz_constant
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (K : Set M) (Kc : IsCompact K) (KT : ∀ x∈K,H.g x (V x) (V x)<0)
    (F : M→Y) (FS : ∀ p,ContDiffOn ℝ ∞ (F∘(extChartAt STModel p).symm) (extChartAt STModel p).target) :
    ∃ C : NNReal,∀ (γ : ℝ→M) (s : ℕ→ℝ) (_M : Monotone s) (n : ℕ),
      (∀ j<n,∃ γ₀ : ℝ→M,
        EqOn γ γ₀ (Icc (s j) (s (j+1))) ∧
        (∀ t∈Icc (s j) (s (j+1)),γ₀ t∈K ∧ ContinuousAt γ₀ t ∧
          ∀ p,γ₀ t∈(extChartAt STModel p).source→
            let b := (extChartAt STModel p)∘γ₀
            ∃ u,HasDerivAt b u t ∧ H.originalAuxiliaryNullMetric V p (b t) u u=1)) →
      LipschitzOnWith C (F∘γ) (Icc (s 0) (s n)) := by
  obtain ⟨D,D0,price⟩ :=
    H.actualS1_original_compact_auxiliary_unit_velocities_bound_same_smooth_observation V VS K Kc KT F FS
  let C : NNReal := ⟨D,D0.le⟩
  refine ⟨C,fun γ s M n P=>?_⟩
  apply Tod4.actualS1_unit_observation_glues_same_price_for_every_finite_word (F∘γ) C s M n
  intro j J
  obtain ⟨γ₀,eq,P⟩ := P j J
  let W := Icc (s j) (s (j+1))
  have H₁ (t : ℝ) (T : t∈W) : ∃ w,HasDerivAt (F∘γ₀) w t ∧ ‖w‖≤D :=
    price γ₀ t (P t T).1 (P t T).2.1 (P t T).2.2
  choose w Dw wB using H₁
  let v := fun t=>if T : t∈W then w t T else (0:Y)
  have vd (t : ℝ) (T : t∈W) : HasDerivAt (F∘γ₀) (v t) t := by simpa only [v,dite_eq_left T] using Dw t T
  have L : LipschitzOnWith C (F∘γ₀) W := by
    apply (convex_Icc (s j) (s (j+1))).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun t T=>(vd t T).hasFDerivAt.hasFDerivWithinAt)
    intro t T
    change ‖ContinuousLinearMap.toSpanSingleton ℝ (v t)‖≤(C:ℝ)
    rw [ContinuousLinearMap.norm_toSpanSingleton]
    change ‖v t‖≤D
    simpa only [v,dite_eq_left T] using wB t T
  apply LipschitzOnWith.of_dist_le_mul
  intro a A b B
  change dist (F (γ a)) (F (γ b))≤_
  rw [eq A,eq B]
  exact L.dist_le_mul a A b B

end
end EMClassification
#print axioms EMClassification.Tod4.actualS1_unit_observation_GLue_same_Lipschitz_price_across_true_junction
#print axioms EMClassification.Tod4.actualS1_unit_observation_glues_same_price_for_every_finite_word
#print axioms EMClassification.ClassificationInput.actualS1_same_compact_finite_unit_word_has_one_observation_Lipschitz_constant
