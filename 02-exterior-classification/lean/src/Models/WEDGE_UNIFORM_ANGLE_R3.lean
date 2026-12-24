import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! A compact-ball proof of the uniform corner angle. It replaces the
subsequence paragraph of C30R L1026–1029 by a finite interior net,
with the same geometric input from the signed gap and positive cone. -/
namespace EMClassification
open Set Filter
open scoped Topology
noncomputable section

theorem original_finite_positive_lower {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι→ℝ) :
    ∃ ε>0,∀i∈s,0<f i→ε≤f i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,fun i hi=>False.elim (Finset.notMem_empty i hi)⟩
  | @insert a s ha h =>
    obtain ⟨δ,hδ,Q⟩ := h
    by_cases p : 0<f a
    · refine ⟨min (f a) δ,lt_min p hδ,?_⟩
      intro i hi h
      rcases Finset.mem_insert.mp hi with e|e
      · subst i; exact min_le_left _ _
      · exact (min_le_right _ _).trans (Q i e h)
    · refine ⟨δ,hδ,?_⟩
      intro i hi h
      rcases Finset.mem_insert.mp hi with e|e
      · subst i; exact False.elim (p h)
      · exact Q i e h

theorem original_wedge_uniform_grade_from_interior_balls
    {E : Type*} [PseudoMetricSpace E] (K S : Set E) (hK : IsCompact K)
    (f m : E→ℝ) (ρ C : ℝ) (hρ : 0<ρ) (hC : 0<C)
    (inner : ∀x∈S,∃c∈K,∀y∈Metric.ball c ρ,0<f y ∧ f y≤C*m x) :
    ∃ δ>0,∀x∈S,δ≤m x := by
  classical
  let U := fun c : K => Metric.ball c.val ρ
  have covered : K⊆⋃c:K,U c := by
    intro c hc
    exact mem_iUnion.mpr ⟨⟨c,hc⟩,Metric.mem_ball_self hρ⟩
  obtain ⟨J,hJ⟩ := hK.elim_finite_subcover U (fun _=>Metric.isOpen_ball) covered
  obtain ⟨ε,hε,price⟩ := original_finite_positive_lower J (fun c=>f c.val)
  refine ⟨ε/C,div_pos hε hC,?_⟩
  intro x hx
  obtain ⟨c,hc,card⟩ := inner x hx
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hJ hc)
  obtain ⟨haj,hca⟩ := mem_iUnion.mp ha
  have ac : a.val∈Metric.ball c ρ := Metric.mem_ball.mpr
    (by simpa only [dist_comm] using (Metric.mem_ball.mp hca))
  obtain ⟨p,q⟩ := card a.val ac
  exact (div_le_iff₀ hC).2 (by linarith only [(price a haj p).trans q])

theorem original_wedge_gradient_has_common_angle
    {E : Type*} [PseudoMetricSpace E] (K W : Set E) (hK : IsCompact K)
    (f p : E→ℝ) (ρ C : ℝ) (hρ : 0<ρ) (hC : 0<C)
    (o : E) (f0 : f o=0) (cf : ContinuousAt f o)
    (inner : ∀x∈W,∃c∈K,∀y∈Metric.ball c ρ,0<f y ∧ f y≤C*(f x+p x)) :
    ∃ δ>0,∀ᶠ x in 𝓝 o, x∈W→δ≤p x := by
  obtain ⟨δ,hδ,H⟩ := original_wedge_uniform_grade_from_interior_balls K W hK
    f (fun x=>f x+p x) ρ C hρ hC inner
  have H0 : f o<δ/2 := by rw [f0]; exact half_pos hδ
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [cf.eventually (Iio_mem_nhds H0)] with x hx hw
  have q := H x hw
  have hx' : f x<δ/2 := hx
  linarith only [q,hx']

end
end EMClassification
#print axioms EMClassification.original_finite_positive_lower
#print axioms EMClassification.original_wedge_uniform_grade_from_interior_balls
#print axioms EMClassification.original_wedge_gradient_has_common_angle
