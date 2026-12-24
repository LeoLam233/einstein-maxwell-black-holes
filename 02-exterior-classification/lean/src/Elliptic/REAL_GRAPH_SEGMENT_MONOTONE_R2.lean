import TOD4_REAL_GRAPH_CONORMAL
import CHRONOLOGY_NORMALIZED_ACTUAL_INTERVAL_R2

/-! Original proof of comparison, first pointwise step: the true
stationary flux is strictly monotone along the actual admissible
slope segment. No timelikeness of the stationary generator is needed. -/
namespace EMClassification.Tod4
open Set
open scoped Manifold
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem trueGraphFluxLine_recenter (g : MetricField M) (x : M)
    (m : ℝ) (α η : TVec x) (t : ℝ) :
    trueGraphFluxLine g x m α η =
      fun s : ℝ => trueGraphFluxLine g x m (α-t • η) η (s-t) := by
  funext s
  have hae : α-s • η = (α-t • η)-(s-t) • η := by
    rw [sub_sub,←add_smul,show t+(s-t)=s by ring]
  unfold trueGraphFluxLine
  rw [hae]

theorem trueGraphFluxLine_hasDerivAtAlong
    (g : MetricField M) (hg : LorentzSignature g)
    (x : M) (m : ℝ) (T α η : TVec x) (t : ℝ)
    (hm : 0 < m) (hP : 0 < -g x (α-t • η) (α-t • η))
    (ht : g x α T = 1) (he : g x η T = 0) (hne : η ≠ 0) :
    let A := α-t • η
    let P := -g x A A
    let d := m / Real.sqrt P * (g x η η + (g x η A)^2 / P)
    HasDerivAt (trueGraphFluxLine g x m α η) d t ∧ 0 < d := by
  let A := α-t • η
  let P := -g x A A
  let d := m / Real.sqrt P * (g x η η + (g x η A)^2 / P)
  have htA : g x A T = 1 := by
    simp [A,map_sub,map_smul,sub_apply,smul_apply,ht,he]
  obtain ⟨hd, hpos⟩ := trueGraphFluxLine_strictSymbol g hg x m T A η hm hP htA he hne
  have hs : HasDerivAt (fun r : ℝ => r-t) 1 t := (hasDerivAt_id' t).sub_const t
  let f : ℝ → ℝ := fun s => s-t
  have hf : HasDerivAt f 1 t := hs
  have h' : HasDerivAt (trueGraphFluxLine g x m A η) d (f t) := by
    simpa [f] using hd
  have hD : HasDerivAt (fun s : ℝ => trueGraphFluxLine g x m A η (s-t)) d t := by
    simpa only [Function.comp_def,f,mul_one] using h'.comp t hf
  exact ⟨(trueGraphFluxLine_recenter g x m α η t).symm ▸ hD,hpos⟩

theorem trueGraphFluxLine_strictAlongAdmissibleSegment
    (g : MetricField M) (hg : LorentzSignature g)
    (x : M) (m : ℝ) (T α η : TVec x)
    (hm : 0 < m) (ht : g x α T = 1) (he : g x η T = 0) (hne : η ≠ 0)
    (hP : ∀ t ∈ Icc (0:ℝ) 1, 0 < -g x (α-t • η) (α-t • η)) :
    trueGraphFluxLine g x m α η 0 < trueGraphFluxLine g x m α η 1 := by
  let f := trueGraphFluxLine g x m α η
  have hD (t : ℝ) (hz : t ∈ Icc (0:ℝ) 1) :=
    trueGraphFluxLine_hasDerivAtAlong g hg x m T α η t hm (hP t hz) ht he hne
  have hc : ContinuousOn f (Icc (0:ℝ) 1) :=
    fun t hz => (hD t hz).1.continuousAt.continuousWithinAt
  have hm : StrictMonoOn f (Icc (0:ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc ?_
    intro s hs
    rw [interior_Icc] at hs
    obtain ⟨hder,hpos⟩ := hD s (Ioo_subset_Icc_self hs)
    rw [hder.deriv]
    exact hpos
  exact hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.trueGraphFluxLine_recenter
#print axioms EMClassification.Tod4.trueGraphFluxLine_hasDerivAtAlong
#print axioms EMClassification.Tod4.trueGraphFluxLine_strictAlongAdmissibleSegment
