import TOD4_S1_ACTUAL_SAME_BOUNDED_ARC_LIMIT_MOVING_ENDS_NONCOLLAPSE

open Set Filter Function Metric TopologicalSpace
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Evaluation at the actual moving end clock keeps every eventual
closed physical end band, even when no finite member starts or ends
on the prescribed limiting compact face itself. -/
theorem actualS1_same_moving_clock_limit_keeps_all_closed_native_bands
    {M Y : Type*} [TopologicalSpace M] [MetricSpace Y]
    (K : Set M) (KC : IsCompact K) (F : M→Y)
    (FE : Topology.IsClosedEmbedding (F∘Subtype.val : K→Y))
    (R s : ℝ) (sR : s∈Icc (0:ℝ) R) (ts : ℕ→ℝ) (tR : ∀ n,ts n∈Icc (0:ℝ) R)
    (TL : Tendsto ts atTop (𝓝 s)) (a : ℕ→ℝ→M) (x : K) (C : NNReal)
    (L : ∀ n,LipschitzOnWith C (F∘a n) (Icc (0:ℝ) R))
    (conv : Tendsto (fun n=>F (a n s)) atTop (𝓝 (F x.val)))
    (B : ℕ→Set M) (BC : ∀ j,IsClosed (B j))
    (endpt : ∀ j,∀ᶠ n in atTop,a n (ts n)∈K∩B j) :
    x.val∈⋂ j,B j := by
  let f : K→Y := F∘Subtype.val
  have fC : Continuous f := FE.isEmbedding.continuous
  have Tdist : Tendsto (fun n=>dist (ts n) s) atTop (𝓝 0) := by
    have H : Tendsto (fun n=>dist (ts n) s) atTop (𝓝 (dist s s)) := TL.dist tendsto_const_nhds
    simpa only [dist_self] using H
  have squeeze : Tendsto (fun n=>F (a n (ts n))) atTop (𝓝 (F x.val)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε E
    have ε0 : 0<ε/2 := half_pos E
    have C₀ : Tendsto (fun n=>(C:ℝ)*dist (ts n) s) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul Tdist
    filter_upwards [C₀.eventually (Iio_mem_nhds ε0),Metric.tendsto_nhds.mp conv (ε/2) ε0] with n A D
    have hL : dist (F (a n (ts n))) (F (a n s))≤(C:ℝ)*dist (ts n) s :=
      (L n).dist_le_mul (ts n) (tR n) s sR
    exact (dist_triangle _ (F (a n s)) _).trans_lt (by linarith only [hL,A,D])
  apply mem_iInter.mpr
  intro j
  let E := f '' {p : K | p.val∈B j}
  have Ecl : IsClosed E := by
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp KC
    exact (((BC j).preimage continuous_subtype_val).isCompact.image fC).isClosed
  have h : F x.val∈E := Ecl.mem_of_tendsto squeeze ((endpt j).mono fun n N=>⟨⟨_,N.1⟩,N.2,rfl⟩)
  obtain ⟨y,Y,Yx⟩ := h
  have same : y=x := FE.isEmbedding.injective Yx
  exact same ▸ Y

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_moving_clock_limit_keeps_all_closed_native_bands
