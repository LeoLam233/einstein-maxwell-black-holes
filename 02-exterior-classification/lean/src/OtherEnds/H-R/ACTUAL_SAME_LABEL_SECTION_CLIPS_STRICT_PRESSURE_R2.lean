import TOD6_OTHER_END_ACTUAL_FIXED_DISK_STRICT_LABEL_CONTINUATION_R2

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- A true inverse section of the same closed label carrier can be
clipped by the strict local scalar pressure without changing its
initial label or sacrificing a rightgoing projected radius. -/
theorem other_end_actual_closed_label_section_clips_by_same_strict_pressure
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (K : Set X)
    (π : X → Y) (f : X → ℝ) (a : ℝ)
    (S : Y → X) (V : Set Y) (hV : IsOpen V)
    (hSC : ContinuousOn S V) (hSK : MapsTo S V K) (hf : ContinuousOn f K)
    (hπ : ∀ y ∈ V, π (S y) = y)
    (q : X) (hQ : π q ∈ V) (hBase : S (π q) = q) (hq : a < f q)
    (P : ℝ → Y) (hP : Continuous P) (b c : ℝ)
    (hbc : b < c) (hp : P b = π q) :
    ∃ d ∈ Ioc b c, ∃ A : OtherEndActualPathPrefix π P q b d,
      MapsTo A.lift (Icc b d) {q | q ∈ K ∧ a < f q} := by
  have hb : P b ∈ V := hp.symm ▸ hQ
  have hW : P ⁻¹' V ∈ 𝓝 b := hP.continuousAt (hV.mem_nhds hb)
  have hCv : ContinuousOn (S ∘ P) (P ⁻¹' V) :=
    hSC.comp hP.continuousOn (fun _ h => h)
  have hKm : MapsTo (S ∘ P) (P ⁻¹' V) K := fun _ h => hSK h
  have hFC : ContinuousAt (f ∘ S ∘ P) b := (hf.comp hCv hKm b hb).continuousAt hW
  have h0 : (f ∘ S ∘ P) b = f q := congrArg f ((congrArg S hp).trans hBase)
  have hH : ∀ᶠ t in 𝓝 b, a < (f ∘ S ∘ P) t :=
    hFC (Ioi_mem_nhds (h0.symm ▸ hq))
  obtain ⟨ε,hε,hLip⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hW hH)
  let d := min c (b+ε/2)
  have hbd : b < d := lt_min hbc (by linarith)
  have hRd (t : ℝ) (ht : t ∈ Icc b d) : P t ∈ V ∧ a < f (S (P t)) := by
    apply hLip
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hu := ht.2.trans (min_le_right c (b+ε/2))
    linarith
  refine ⟨d,⟨hbd,min_le_left _ _⟩,⟨S ∘ P,(congrArg S hp).trans hBase,?_,?_⟩,?_⟩
  · exact hSC.comp hP.continuousOn (fun t ht => (hRd t ht).1)
  · exact fun t ht => hπ (P t) (hRd t ht).1
  · exact fun t ht => ⟨hSK (hRd t ht).1,(hRd t ht).2⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_closed_label_section_clips_by_same_strict_pressure