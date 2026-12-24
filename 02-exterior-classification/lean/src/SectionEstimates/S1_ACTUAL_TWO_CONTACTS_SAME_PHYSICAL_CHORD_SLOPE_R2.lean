import TOD4_S1_ACTUAL_WEAK_HEIGHT_CONTACT_LINE_LIPSCHITZ

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- On the interior of the genuine corner gap the two endpoint contacts
are separated. An arbitrary number of alternations between the old cut
and its two faces still costs precisely the original chord slope bound.
No pointwise differentiability on either contact set is used. -/
theorem actualS1_same_height_two_distinct_contacts_one_chord_slope
    (f g h : ℝ → ℝ) (a b L : ℝ) (ab : a ≤ b)
    (fc : ContinuousOn f (Icc a b)) (gc : ContinuousOn g (Icc a b))
    (hc : ContinuousOn h (Icc a b))
    (gap : ∀ t ∈ Icc a b, g t < h t)
    (loc : ∀ t ∈ Ioo a b, f t ≠ g t → f t ≠ h t →
      DifferentiableAt ℝ f t ∧ |deriv f t| ≤ L)
    (lg : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → |g y - g x| ≤ L * (y - x))
    (lh : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → |h y - h x| ≤ L * (y - x)) :
    |f b - f a| ≤ L * (b - a) := by
  let c : ℝ → ℝ := fun t => max a (min b t)
  have cc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have ci (t : ℝ) : c t ∈ Icc a b :=
    ⟨le_max_left _ _, max_le ab (min_le_left _ _)⟩
  have fix (t : ℝ) (T : t ∈ Icc a b) : c t = t := by
    change max a (min b t) = t
    rw [min_eq_right T.2, max_eq_right T.1]
  let F := f ∘ c
  let G := g ∘ c
  let J := h ∘ c
  have FC : Continuous F :=
    continuousOn_univ.mp (fc.comp cc.continuousOn (fun t _ => ci t))
  have GC : Continuous G :=
    continuousOn_univ.mp (gc.comp cc.continuousOn (fun t _ => ci t))
  have JC : Continuous J :=
    continuousOn_univ.mp (hc.comp cc.continuousOn (fun t _ => ci t))
  have FF (t : ℝ) (T : t ∈ Icc a b) : F t = f t := by
    change f (c t) = f t
    rw [fix t T]
  have GG (t : ℝ) (T : t ∈ Icc a b) : G t = g t := by
    change g (c t) = g t
    rw [fix t T]
  have JJ (t : ℝ) (T : t ∈ Icc a b) : J t = h t := by
    change h (c t) = h t
    rw [fix t T]
  have d (t : ℝ) (T : t ∈ Ioo a b) (tg : F t ≠ G t) (th : F t ≠ J t) :
      DifferentiableAt ℝ F t ∧ |deriv F t| ≤ L := by
    have T' := Ioo_subset_Icc_self T
    rw [FF t T', GG t T'] at tg
    rw [FF t T', JJ t T'] at th
    obtain ⟨fd,fb⟩ := loc t T tg th
    have FE : F =ᶠ[𝓝 t] f :=
      (show ∀ᶠ q in 𝓝 t,q∈Ioo a b from isOpen_Ioo.mem_nhds T).mono fun q Q => FF q (Ioo_subset_Icc_self Q)
    have D := fd.hasDerivAt.congr_of_eventuallyEq FE
    exact ⟨D.differentiableAt, by rw [D.deriv]; exact fb⟩
  have gl (x : ℝ) (X : x ∈ Icc a b) (y : ℝ) (Y : y ∈ Icc a b) (xy : x ≤ y) :
      |G y - G x| ≤ L * (y - x) := by
    rw [GG x X, GG y Y]
    exact lg x X y Y xy
  have jl (x : ℝ) (X : x ∈ Icc a b) (y : ℝ) (Y : y ∈ Icc a b) (xy : x ≤ y) :
      |J y - J x| ≤ L * (y - x) := by
    rw [JJ x X, JJ y Y]
    exact lh x X y Y xy
  let C := Icc a b ∩ {t : ℝ | |F t - F a| ≤ L * (t - a)}
  have cC : IsCompact C :=
    isCompact_Icc.inter_right (isClosed_le (FC.sub continuous_const).abs
      (continuous_const.mul (continuous_id.sub continuous_const)))
  have A : a ∈ C := ⟨⟨le_rfl, ab⟩, by simp⟩
  obtain ⟨x, X, maxX⟩ := cC.exists_isMaxOn ⟨a, A⟩ continuous_id.continuousOn
  have xb : x = b := by
    apply le_antisymm X.1.2
    by_contra! xb
    have localExtend (p q : ℝ → ℝ) (pc : Continuous p) (qc : Continuous q)
        (xq : F x ≠ q x)
        (dd : ∀ t ∈ Ioo a b, F t ≠ p t → F t ≠ q t →
          DifferentiableAt ℝ F t ∧ |deriv F t| ≤ L)
        (pl : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
          |p v - p u| ≤ L * (v - u)) :
        ∃ z ∈ C, x < z := by
      obtain ⟨r, r0, R⟩ := Metric.isOpen_iff.mp (isClosed_eq FC qc).isOpen_compl x xq
      let δ := min (r / 2) ((b - x) / 2)
      let z := x + δ
      have δ0 : 0 < δ := lt_min (by positivity) (by linarith only [xb])
      have δr : δ < r := (min_le_left _ _).trans_lt (by linarith only [r0])
      have az : a ≤ z := X.1.1.trans (le_add_of_nonneg_right δ0.le)
      have zb : z ≤ b := by
        have d := min_le_right (r / 2) ((b - x) / 2)
        dsimp only [z, δ]
        linarith only [d, xb]
      have xz : x < z := lt_add_of_pos_right _ δ0
      have leg : |F z - F x| ≤ L * (z - x) := by
        refine actualS1_same_height_on_weak_contact_and_original_cut_line_is_Lipschitz
          F p x z L xz.le FC pc (fun t T np => ?_) (fun u U v V uv => ?_)
        · have B : t ∈ ball x r := by
            rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr T.1.le)]
            exact (sub_lt_sub_right T.2 x).trans_le (show z-x ≤ r by dsimp only [z]; linarith only [δr])
          exact dd t ⟨X.1.1.trans_lt T.1, T.2.trans_le zb⟩ np (R B)
        · exact pl u ⟨X.1.1.trans U.1, U.2.trans zb⟩
            v ⟨X.1.1.trans V.1, V.2.trans zb⟩ uv
      refine ⟨z, ⟨⟨az, zb⟩, ?_⟩, xz⟩
      have T := (abs_add_le (F z - F x) (F x - F a)).trans (add_le_add leg X.2)
      rw [show (F z - F x) + (F x - F a) = F z - F a by ring] at T
      exact T.trans_eq (by ring)
    have late : ∃ z ∈ C, x < z := by
      by_cases xG : F x = G x
      · have xJ : F x ≠ J x := by
          rw [xG, GG x X.1, JJ x X.1]
          exact (gap x X.1).ne
        exact localExtend G J GC JC xJ d gl
      · exact localExtend J G JC GC xG (fun t T tj tg => d t T tg tj) jl
    obtain ⟨z, Z, xz⟩ := late
    exact xz.not_ge (maxX Z)
  have B : b ∈ C := xb ▸ X
  have R : |F b - F a| ≤ L * (b - a) := B.2
  rw [FF a ⟨le_rfl, ab⟩, FF b ⟨ab, le_rfl⟩] at R
  exact R

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_height_two_distinct_contacts_one_chord_slope
