import TOD6_OTHER_END_ACTUAL_ORIENTED_TIMED_PREFIX_UNIQUENESS_R2
open Set Filter Function Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

/-- A timed continuation carries an exact phase rule, not an arbitrary
position curve. Its compatibility is supplied by the original arclength
germ and the original unit orientation. -/
structure OtherEndTimedPhasePrefix
    (J : ℝ → (ℝ → X) → Prop) (x : X) (b : ℝ) where
  state : ℝ → X
  initial : state 0 = x
  cont : ContinuousOn state (Icc 0 b)
  rule : J b state

theorem other_end_actual_same_timed_prefixes_glue_below_stop
    (J : ℝ → (ℝ → X) → Prop) (x : X)
    (hUnique : ∀ c d, 0 ≤ c → c ≤ d →
      ∀ A : OtherEndTimedPhasePrefix J x c, ∀ B : OtherEndTimedPhasePrefix J x d,
        EqOn A.state B.state (Icc 0 c))
    (D : Set ℝ) (hD : D.Nonempty)
    (hPref : ∀ b ∈ D, Nonempty (OtherEndTimedPhasePrefix J x b))
    (ha : 0 < sSup D) :
    ∃ F : ℝ → X, F 0 = x ∧ ContinuousOn F (Ico 0 (sSup D)) ∧
      ∀ b : ℝ, ∀ A : OtherEndTimedPhasePrefix J x b,
        EqOn F A.state (Icc 0 b ∩ Ico 0 (sSup D)) := by
  classical
  let I := Ico (0:ℝ) (sSup D)
  have hLong (t : ℝ) (ht : t ∈ I) : ∃ b, b ∈ D ∧ t < b := by
    obtain ⟨b,hb,hlt⟩ := exists_lt_of_lt_csSup hD ht.2
    exact ⟨b,hb,hlt⟩
  choose b hb hbT using hLong
  let W (t : ℝ) (ht : t ∈ I) := Classical.choice (hPref (b t ht) (hb t ht))
  let F (t : ℝ) := if ht : t ∈ I then (W t ht).state t else x
  have hRead (t : ℝ) (ht : t ∈ I) : F t = (W t ht).state t := dite_eq_left ht
  have hSame {c t : ℝ} (A : OtherEndTimedPhasePrefix J x c)
      (ht : t ∈ I) (hc : t ≤ c) : F t = A.state t := by
    rw [hRead t ht]
    rcases le_total (b t ht) c with hl|hl
    · exact hUnique _ _ (ht.1.trans (hbT t ht).le) hl (W t ht) A ⟨ht.1,(hbT t ht).le⟩
    · exact (hUnique _ _ (ht.1.trans hc) hl A (W t ht) ⟨ht.1,hc⟩).symm
  refine ⟨F,(hRead 0 ⟨le_rfl,ha⟩).trans (W 0 ⟨le_rfl,ha⟩).initial,?_,?_⟩
  · intro t ht
    let A := W t ht
    have htA : t ∈ Icc 0 (b t ht) := ⟨ht.1,(hbT t ht).le⟩
    have hlt : ∀ᶠ s in 𝓝[I] t, s < b t ht :=
      nhdsWithin_le_nhds (Iio_mem_nhds (hbT t ht))
    have hMem : ∀ᶠ s in 𝓝[I] t, s ∈ Icc 0 (b t ht) := by
      filter_upwards [self_mem_nhdsWithin,hlt] with s hs hsT
      exact ⟨hs.1,hsT.le⟩
    have hLe : 𝓝[I] t ≤ 𝓝[Icc 0 (b t ht)] t := by
      rw [nhdsWithin]
      exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hMem)
    have hEq : A.state =ᶠ[𝓝[I] t] F := by
      filter_upwards [self_mem_nhdsWithin,hlt] with s hs hsT
      exact (hSame A hs hsT.le).symm
    change Tendsto F (𝓝[I] t) (𝓝 (F t))
    rw [hRead t ht]
    exact ((A.cont t htA).mono_left hLe).congr' hEq
  · intro b A t ht
    exact hSame A ht.2 ht.1.2

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_timed_prefixes_glue_below_stop
