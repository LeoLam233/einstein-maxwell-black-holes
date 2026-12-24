import TOD4_GRAPH_ACTUAL_HOLDER_BANACH_PAIR_R3
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Pass from the same pointwise Newton limits and a uniform true
Hölder bound to uniform convergence on each actual compact chart.
The same finite net is used for every function in the tail. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology
noncomputable section

variable {X : Type*} [MetricSpace X]

theorem actualGraph_simultaneous_Holder_pointwise_gives_uniformOn
    (K : Set X) (k : IsCompact K) (α C : ℝ) (α₀ : 0<α) (C₀ : 0≤C)
    (f : ℕ→X→ℝ) (g : X→ℝ)
    (F : ∀ n,∀ x∈K,∀ y∈K,|f n x-f n y|≤C*(dist x y)^α)
    (G : ∀ x∈K,∀ y∈K,|g x-g y|≤C*(dist x y)^α)
    (pointwise : ∀ x∈K,Tendsto (fun n=>f n x) atTop (𝓝 (g x))) :
    TendstoUniformlyOn f g atTop K := by
  classical
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let M := C+1
  have M₀ : 0<M := by dsimp [M]; positivity
  let δ := (ε/(4*M))^(1/α)
  have e₀ : 0<ε/(4*M) := div_pos hε (by positivity)
  have δ₀ : 0<δ := Real.rpow_pos_of_pos e₀ _
  have e : δ^α=ε/(4*M) := by
    unfold δ
    rw [←Real.rpow_mul e₀.le,show 1/α*α=1 by field_simp [α₀.ne'],Real.rpow_one]
  have cost (x y : X) (h : dist x y<δ) : C*(dist x y)^α≤ε/4 := by
    have p := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg h.le α₀.le) C₀
    rw [e] at p
    calc
      _ ≤ C*(ε/(4*M)) := p
      _ ≤ M*(ε/(4*M)) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) e₀.le
      _ = _ := by field_simp [M₀.ne']
  let U := fun z : K=>ball (z:X) δ
  have cv : K⊆⋃ z,U z := fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self δ₀⟩
  obtain ⟨T,cover⟩ := k.elim_finite_subcover U (fun _=>isOpen_ball) cv
  have E (x : K) : ∀ᶠ n in atTop,dist (g x) (f n x)<ε/4 := by
    have h := (Metric.tendsto_nhds.mp (pointwise x x.property)) (ε/4) (by positivity)
    exact h.mono (fun n hn=>by rwa [dist_comm] at hn)
  have ET (S : Finset K) : ∀ᶠ n in atTop,∀ x∈S,dist (g x) (f n x)<ε/4 := by
    induction S using Finset.induction_on with
    | empty=> simp
    | insert a S ha ih=>
      filter_upwards [E a,ih] with n ea el x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact ea
      · exact el x hx
  filter_upwards [ET T] with n en x hx
  obtain ⟨y,hy⟩ := mem_iUnion.mp (cover hx)
  obtain ⟨hyT,hyx⟩ := mem_iUnion.mp hy
  have p : dist x y<δ := mem_ball.mp hyx
  have gxy : dist (g x) (g y)≤ε/4 := by
    rw [Real.dist_eq]
    exact (G x hx y y.property).trans (cost x y p)
  have fxy : dist (f n y) (f n x)≤ε/4 := by
    rw [dist_comm,Real.dist_eq]
    exact (F n x hx y y.property).trans (cost x y p)
  have t₁ := dist_triangle (g x) (g y) (f n x)
  have t₂ := dist_triangle (g y) (f n y) (f n x)
  linarith only [t₁,t₂,gxy,fxy,en y hyT,hε]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_simultaneous_Holder_pointwise_gives_uniformOn
