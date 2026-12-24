import TOD6_OTHER_END_ACTUAL_TRUE_PATH_PREFIX_R2
open Set Filter Function Topology
namespace EMClassification
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [T2Space X]

/-- The union up to the first possible stopping time is one continuous
lift. The witnesses are finite prefixes of the same original path. -/
theorem other_end_actual_unique_prefixes_glue_below_supremum
    (π : X → Y) (P : ℝ → Y) (x : X) (a : ℝ)
    (hLocal : ∀ q : X, ∃ U ∈ 𝓝 q, InjOn π U)
    (D : Set ℝ) (hD : D.Nonempty)
    (hPref : ∀ b ∈ D, Nonempty (OtherEndActualPathPrefix π P x a b))
    (ha : a < sSup D) :
    ∃ F : ℝ → X, F a = x ∧ ContinuousOn F (Ico a (sSup D)) ∧
      (∀ t ∈ Ico a (sSup D), π (F t) = P t) ∧
      ∀ b ∈ D, ∀ A : OtherEndActualPathPrefix π P x a b,
        EqOn F A.lift (Icc a b ∩ Ico a (sSup D)) := by
  classical
  let I := Ico a (sSup D)
  have hLong (t : ℝ) (ht : t ∈ I) :
      ∃ b, b ∈ D ∧ t < b := by
    obtain ⟨b,hb,hlt⟩ := exists_lt_of_lt_csSup hD ht.2
    exact ⟨b,hb,hlt⟩
  choose b hb hbT using hLong
  let W (t : ℝ) (ht : t ∈ I) := Classical.choice (hPref (b t ht) (hb t ht))
  let F (t : ℝ) := if ht : t ∈ I then (W t ht).lift t else x
  have hRead (t : ℝ) (ht : t ∈ I) : F t = (W t ht).lift t := dite_eq_left ht
  have hSame {c t : ℝ} (A : OtherEndActualPathPrefix π P x a c)
      (ht : t ∈ I) (hc : t ≤ c) : F t = A.lift t := by
    rw [hRead t ht]
    rcases le_total (b t ht) c with hl|hl
    · exact other_end_actual_prefix_agreement_on_smaller_true_interval π P x a _ _
        (ht.1.trans (hbT t ht).le) hl hLocal (W t ht) A ⟨ht.1,(hbT t ht).le⟩
    · exact (other_end_actual_prefix_agreement_on_smaller_true_interval π P x a _ _
        (ht.1.trans hc) hl hLocal A (W t ht) ⟨ht.1,hc⟩).symm
  refine ⟨F,(hRead a ⟨le_rfl,ha⟩).trans (W a ⟨le_rfl,ha⟩).initial,?_,?_,?_⟩
  · intro t ht
    let A := W t ht
    have htA : t ∈ Icc a (b t ht) := ⟨ht.1,(hbT t ht).le⟩
    have hlt : ∀ᶠ s in 𝓝[I] t, s < b t ht :=
      nhdsWithin_le_nhds (Iio_mem_nhds (hbT t ht))
    have hMem : ∀ᶠ s in 𝓝[I] t, s ∈ Icc a (b t ht) := by
      filter_upwards [self_mem_nhdsWithin,hlt] with s hs hsT
      exact ⟨hs.1,hsT.le⟩
    have hLe : 𝓝[I] t ≤ 𝓝[Icc a (b t ht)] t := by
      rw [nhdsWithin]
      exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hMem)
    have hEq : A.lift =ᶠ[𝓝[I] t] F := by
      filter_upwards [self_mem_nhdsWithin,hlt] with s hs hsT
      exact (hSame A hs hsT.le).symm
    change Tendsto F (𝓝[I] t) (𝓝 (F t))
    rw [hRead t ht]
    exact ((A.cont t htA).mono_left hLe).congr' hEq
  · intro t ht
    rw [hRead t ht]
    exact (W t ht).read t ⟨ht.1,(hbT t ht).le⟩
  · intro b _ A t ht
    exact hSame A ht.2 ht.1.2

end
end EMClassification
#print axioms EMClassification.other_end_actual_unique_prefixes_glue_below_supremum