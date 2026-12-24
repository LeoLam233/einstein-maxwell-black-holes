import TOD6_OTHER_END_ACTUAL_TRUE_PATH_PREFIX_R2
import TOD6_OTHER_END_ACTUAL_PATH_CONNECTED_TAILS
open Set Filter Function Topology
namespace EMClassification
noncomputable section
variable {X Y : Type*} [TopologicalSpace X]

/-- Add the unique physical label at the first stopping time. This
extends the finite-prefix carrier while preserving the same lift. -/
theorem other_end_actual_close_lift_prefix_at_one_sided_limit
    (π : X → Y) (P : ℝ → Y) (x y : X) (a b : ℝ) (hab : a < b)
    (F : ℝ → X) (h0 : F a = x) (hF : ContinuousOn F (Ico a b))
    (hRead : ∀ t ∈ Ico a b, π (F t) = P t)
    (hy : Tendsto F (𝓝[<] b) (𝓝 y)) (hyP : π y = P b) :
    ∃ B : OtherEndActualPathPrefix π P x a b, B.lift b = y ∧
      EqOn B.lift F (Ico a b) := by
  let G : ℝ → X := fun t => if t = b then y else F t
  have hGb : G b = y := ite_eq_left rfl
  have hGI : EqOn G F (Ico a b) := fun t ht => ite_eq_right ht.2.ne
  have hEq : Icc a b = Ico a b ∪ {b} := by
    ext t
    constructor
    · intro ht
      rcases lt_or_eq_of_le ht.2 with hh|he
      · exact Or.inl ⟨ht.1,hh⟩
      · exact Or.inr he
    · rintro (ht|rfl)
      · exact ⟨ht.1,ht.2.le⟩
      · exact ⟨hab.le,le_rfl⟩
  have hC : ContinuousOn G (Icc a b) := by
    intro t ht
    by_cases he : t = b
    · subst t
      change Tendsto G (𝓝[Icc a b] b) (𝓝 (G b))
      rw [hEq,nhdsWithin_union,hGb]
      refine tendsto_sup.mpr ⟨?_,?_⟩
      · have hle : 𝓝[Ico a b] b ≤ 𝓝[<] b :=
          nhdsWithin_mono _ (fun _ hs => hs.2)
        refine (hy.mono_left hle).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (hGI hs).symm
      · rw [nhdsWithin_singleton]
        change Filter.map G (pure b) ≤ 𝓝 y
        rw [Filter.map_pure,hGb]
        exact pure_le_nhds _
    · have htb : t < b := lt_of_le_of_ne ht.2 he
      have htI : t ∈ Ico a b := ⟨ht.1,htb⟩
      have hNear : ∀ᶠ s in 𝓝[Icc a b] t, s ∈ Ico a b := by
        filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds htb)] with s hs hb'
        exact ⟨hs.1,hb'⟩
      have hle : 𝓝[Icc a b] t ≤ 𝓝[Ico a b] t := by
        rw [nhdsWithin]
        exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hNear)
      change Tendsto G _ (𝓝 (G t))
      rw [hGI htI]
      refine ((hF t htI).mono_left hle).congr' ?_
      exact hNear.mono fun s hs => (hGI hs).symm
  let B : OtherEndActualPathPrefix π P x a b :=
    ⟨G,(hGI ⟨le_rfl,hab⟩).trans h0,hC,fun t ht => by
      rcases lt_or_eq_of_le ht.2 with hl|rfl
      · rw [hGI ⟨ht.1,hl⟩]; exact hRead t ⟨ht.1,hl⟩
      · rw [hGb]; exact hyP⟩
  exact ⟨B,hGb,hGI⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_close_lift_prefix_at_one_sided_limit
