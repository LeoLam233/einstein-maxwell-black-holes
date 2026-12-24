import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Genuine compactness of each original Hölder jet
on a closed chart buffer. The same exponent and constant
survive the sup-norm limit (there is no assertion of smooth
density in the full Hölder norm). -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology BoundedContinuousFunction
noncomputable section

theorem actualGraph_compact_same_Holder_jet_subsequence
    {X : Type*} [MetricSpace X] [CompactSpace X]
    (q : ℕ→X→ᵇℝ) (α C : ℝ) (ha : 0<α) (hC : 0≤C)
    (b : ∀ n x,|q n x|≤C) (H : ∀ n x y,|q n x-q n y|≤C*dist x y^α) :
    ∃ v : X→ᵇℝ,∃ s : ℕ→ℕ,StrictMono s ∧ Tendsto (q∘s) atTop (𝓝 v) ∧
      (∀ x,|v x|≤C) ∧ ∀ x y,|v x-v y|≤C*dist x y^α := by
  let A := range q
  have E : Equicontinuous ((↑) : A→X→ℝ) := by
    intro x
    apply Metric.equicontinuousAt_iff_pair.mpr
    intro η η₀
    let d := (η/(2*(C+1)))^(1/α)
    have cp : 0<2*(C+1) := by positivity
    have bp : 0<η/(2*(C+1)) := div_pos η₀ cp
    have d₀ : 0<d := Real.rpow_pos_of_pos bp _
    have pd : d^α=η/(2*(C+1)) := by
      dsimp only [d]
      rw [←Real.rpow_mul bp.le,show 1/α*α=1 by field_simp [ha.ne'],Real.rpow_one]
    refine ⟨ball x (d/2),ball_mem_nhds x (half_pos d₀),fun x' hx' y hy Q=>?_⟩
    obtain ⟨n,hn⟩ := Q.property
    have leg : dist x' y≤d := by
      have u := mem_ball.mp hx'
      have v := mem_ball.mp hy
      have w := dist_triangle_right x' y x
      linarith only [u,v,w]
    change dist (Q.val x') (Q.val y)<η
    rw [←hn,Real.dist_eq]
    refine ((H n x' y).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg leg ha.le) hC)).trans_lt ?_
    rw [pd,←mul_div_assoc]
    apply (div_lt_iff₀ cp).mpr
    nlinarith only [mul_nonneg η₀.le hC,η₀]
  have K : IsCompact (closure A) := BoundedContinuousFunction.arzela_ascoli (Icc (-C) C) isCompact_Icc
    A (fun f x hf=>by obtain ⟨n,rfl⟩ := hf; exact abs_le.mp (b n x)) E
  obtain ⟨v,_,s,S,vQ⟩ := K.isSeqCompact.subseq_of_frequently_in
    (show ∃ᶠ n in atTop,q n∈closure A from
      (Eventually.of_forall (fun n=>subset_closure (mem_range_self n))).frequently)
  refine ⟨v,s,S,vQ,?_,?_⟩
  · intro x
    have P : Tendsto (fun n=>q (s n) x) atTop (𝓝 (v x)) :=
      (((BoundedContinuousFunction.lipschitz_eval_const x).continuous).tendsto v).comp vQ
    exact le_of_tendsto P.abs (Eventually.of_forall (fun n=>b (s n) x))
  · intro x y
    have P : Tendsto (fun n=>q (s n) x) atTop (𝓝 (v x)) :=
      (((BoundedContinuousFunction.lipschitz_eval_const x).continuous).tendsto v).comp vQ
    have Y : Tendsto (fun n=>q (s n) y) atTop (𝓝 (v y)) :=
      (((BoundedContinuousFunction.lipschitz_eval_const y).continuous).tendsto v).comp vQ
    exact le_of_tendsto (P.sub Y).abs (Eventually.of_forall (fun n=>H (s n) x y))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_compact_same_Holder_jet_subsequence
