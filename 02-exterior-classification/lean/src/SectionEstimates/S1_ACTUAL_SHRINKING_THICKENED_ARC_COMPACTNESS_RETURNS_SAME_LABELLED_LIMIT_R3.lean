import TOD4_S1_ACTUAL_BOUNDED_CAUSAL_ARC_UNIFORM_SUBSEQUENCE
import TOD4_TOD5_S1_ACTUAL_SHRINKING_THICKENED_ARCS_KEEP_THEIR_OWN_SEPARATED_SOURCE_MODULUS

open Set Filter Function Metric TopologicalSpace
open scoped Topology BoundedContinuousFunction
namespace EMClassification.Tod4
noncomputable section

/-- Eventual common arc moduli suffice for Ascoli on a compact
time interval. For each modulus, the finitely many initial true
continuous paths pay their own common smaller radius. The
resulting sequence uses the original source compact carrier:
a limit in a shrinking neighborhood family lies in the
identical embedded closed K, rather than just in its projection. -/
theorem actualS1_same_compact_thickened_arc_eventual_modulus_has_true_labelled_uniform_limit
    {I X : Type*} [MetricSpace I] [CompactSpace I] [MetricSpace X]
    (K C : Set X) (Kc : IsCompact K) (Cc : IsCompact C)
    (u : ℕ→I→ᵇX) (Cmem : ∀ n t,u n t∈C)
    (near : ∀ V : Set X,IsOpen V→K⊆V→∀ᶠ n in atTop,∀ t,u n t∈V)
    (modulus : ∀ ε>0,∃ δ>0,∀ᶠ n in atTop,∀ s t,dist s t<δ→dist (u n s) (u n t)<ε) :
    ∃ v : I→ᵇX,∃ ρ : ℕ→ℕ,StrictMono ρ ∧ Tendsto (u∘ρ) atTop (𝓝 v) ∧ ∀ t,v t∈K := by
  classical
  have Full : ∀ ε>0,∃ δ>0,∀ n s t,dist s t<δ→dist (u n s) (u n t)<ε := by
    intro ε e0
    obtain ⟨δ,δ0,tail⟩ := modulus ε e0
    obtain ⟨N,H⟩ := eventually_atTop.1 tail
    have pre (i : Fin N) : ∀ᶠ r in 𝓝[>] (0:ℝ),∀ s t,dist s t<r→dist (u i s) (u i t)<ε := by
      have B : UniformContinuousOn (u i : I→X) (univ : Set I) :=
        isCompact_univ.uniformContinuousOn_of_continuous (u i).continuous.continuousOn
      obtain ⟨r,r0,P⟩ := Metric.uniformContinuousOn_iff.mp B ε e0
      have smaller : ∀ᶠ ρ in 𝓝 (0:ℝ),ρ<r := Iio_mem_nhds r0
      filter_upwards [smaller.filter_mono nhdsWithin_le_nhds] with ρ H s t Z
      exact P s (mem_univ s) t (mem_univ t) (Z.trans H)
    have all : ∀ᶠ r in 𝓝[>] (0:ℝ),∀ i : Fin N,∀ s t,dist s t<r→dist (u i s) (u i t)<ε :=
      Filter.eventually_all.mpr pre
    have hδ : ∀ᶠ r in 𝓝 (0:ℝ),r<δ := Iio_mem_nhds δ0
    obtain ⟨r,⟨Hf,Hr⟩,R⟩ := ((all.and (hδ.filter_mono nhdsWithin_le_nhds)).and
      (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0:ℝ),0<r)).exists
    refine ⟨r,R,fun n s t Q=>?_⟩
    rcases lt_or_ge n N with h|h
    · exact Hf ⟨n,h⟩ s t Q
    · exact H n h s t (Q.trans Hr)
  let A := range u
  have eq : Equicontinuous ((↑) : A→I→X) := by
    apply UniformEquicontinuous.equicontinuous
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε e0
    obtain ⟨r,r0,H⟩ := Full ε e0
    refine ⟨r,r0,?_⟩
    intro s t st x
    obtain ⟨n,N⟩ := x.property
    rw [←N]
    exact H n s t st
  have Ac : IsCompact (closure A) := BoundedContinuousFunction.arzela_ascoli C Cc A
    (fun f t F=>by obtain ⟨n,rfl⟩ := F; exact Cmem n t) eq
  obtain ⟨v,_,ρ,mon,T⟩ := Ac.isSeqCompact (x:=u) (fun n=>subset_closure (mem_range_self n))
  have point (t : I) : Tendsto (fun n=>u (ρ n) t) atTop (𝓝 (v t)) :=
    ((BoundedContinuousFunction.lipschitz_eval_const t).continuous.tendsto v).comp T
  refine ⟨v,ρ,mon,T,fun t=>?_⟩
  by_contra N
  obtain ⟨r,r0,R⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Kc.isClosed.isOpen_compl.mem_nhds N)
  let V := (closedBall (v t) r)ᶜ
  have Vopen : IsOpen V := isOpen_compl_iff.mpr isClosed_closedBall
  have KV : K⊆V := fun x X Y=>R Y X
  have avoid : ∀ᶠ n in atTop,∀ s,u (ρ n) s∈V := (mon.tendsto_atTop).eventually (near V Vopen KV)
  have hit := (point t).eventually (ball_mem_nhds (v t) r0)
  obtain ⟨n,B,D⟩ := (avoid.and hit).exists
  exact B t (ball_subset_closedBall D)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_compact_thickened_arc_eventual_modulus_has_true_labelled_uniform_limit