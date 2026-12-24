import TOD6_OTHER_END_ACTUAL_PATH_CONNECTED_TAILS
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.FieldSimp
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [MetricSpace X] [CompleteSpace X]

theorem other_end_actual_spatial_lift_has_limit_from_uniform_speed
    (a b L : ℝ) (hab : a < b) (hL : 0 ≤ L) (G : ℝ → X)
    (hG : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, dist (G s) (G t) ≤ L*dist s t) :
    ∃ x, Tendsto G (𝓝[<] b) (𝓝 x) := by
  let F : Filter ℝ := 𝓝[<] b
  have hF : NeBot F := by dsimp [F]; infer_instance
  have hDom : Ioo a b ∈ F := by
    change Ioi a ∩ Iio b ∈ 𝓝[<] b
    exact inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hab)) self_mem_nhdsWithin
  have hC : Cauchy (Filter.map G F) := by
    refine Metric.cauchy_iff.mpr ⟨hF.map _,?_⟩
    intro ε hε
    let δ := ε/(4*(L+1))
    have hd : 0 < δ := div_pos hε (mul_pos (by norm_num) (by linarith))
    let U := Ioo a b ∩ ball b δ
    have hU : U ∈ F := inter_mem hDom (nhdsWithin_le_nhds (ball_mem_nhds b hd))
    refine ⟨G '' U,mem_map.2 (mem_of_superset hU (fun _ ht => mem_image_of_mem G ht)),?_⟩
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
    have hst : dist s t < 2*δ := by
      have hs' : dist s b < δ := mem_ball.mp hs.2
      have ht' : dist t b < δ := mem_ball.mp ht.2
      have hTriangle := dist_triangle s b t
      rw [dist_comm b t] at hTriangle
      linarith [hs',ht']
    have hPrice : L*dist s t ≤ (L+1)*(2*δ) :=
      mul_le_mul (by linarith) hst.le (dist_nonneg) (by linarith)
    refine ((hG s hs.1 t ht.1).trans hPrice).trans_lt ?_
    have hh : (L+1)*(2*δ) = ε/2 := by
      dsimp [δ]
      field_simp [show L+1 ≠ 0 by linarith]; norm_num
    rw [hh]
    exact half_lt_self hε
  exact cauchy_map_iff_exists_tendsto.mp hC

end
end EMClassification
#print axioms EMClassification.other_end_actual_spatial_lift_has_limit_from_uniform_speed
