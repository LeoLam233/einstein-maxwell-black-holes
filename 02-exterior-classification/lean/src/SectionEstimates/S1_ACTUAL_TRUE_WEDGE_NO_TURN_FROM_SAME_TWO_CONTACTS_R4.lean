import TOD4_TOD5_S1_ACTUAL_TWO_CONTACTS_SAME_PHYSICAL_CHORD_SLOPE_R2
import TOD2_WEDGE_ACTUAL_CORNER_TURN_CHORD_R5
import Mathlib.Analysis.InnerProductSpace.LinearMap

open Set Filter Function Metric
open scoped Topology RealInnerProductSpace
namespace EMClassification.Tod4
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The space derivative of the actual visible height is checked only
on the old smooth cut when both physical null contacts are absent.
Along the true chord, the two null face contacts recover precisely
the same bound, without an artificial global derivative. -/
theorem actualS1_original_two_null_face_contacts_pay_same_weak_chord
    (f lo hi : E → ℝ) (ρ L : ℝ) (p q : E)
    (P : p ∈ ball 0 ρ) (Q : q ∈ ball 0 ρ)
    (gap : ∀ s ∈ Icc (0:ℝ) 1, lo ((1-s) • p + s • q) < hi ((1-s) • p + s • q))
    (fc : ContinuousOn f (ball 0 ρ ∩ {x | lo x < hi x}))
    (fd : ∀ x ∈ ball 0 ρ ∩ {x | lo x < hi x}, f x ≠ lo x → f x ≠ hi x →
      DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ L)
    (ld : ∀ x ∈ ball 0 ρ ∩ {x | lo x < hi x},
      DifferentiableAt ℝ lo x ∧ ‖fderiv ℝ lo x‖ ≤ L)
    (hd : ∀ x ∈ ball 0 ρ ∩ {x | lo x < hi x},
      DifferentiableAt ℝ hi x ∧ ‖fderiv ℝ hi x‖ ≤ L) :
    |f p - f q| ≤ L * ‖p - q‖ := by
  let c : ℝ → E := fun s => p + s • (q-p)
  let O := ball (0:E) ρ ∩ {x | lo x < hi x}
  have e (s : ℝ) : c s = (1-s) • p + s • q := by
    dsimp only [c]
    rw [smul_sub,sub_smul,one_smul]
    abel
  have ce (s : ℝ) : HasDerivAt c (q-p) s := by
    change HasDerivAt (fun t : ℝ=>p+t • (q-p)) (q-p) s
    simpa only [one_smul] using
      ((hasDerivAt_id' s).smul_const (q-p)).const_add p
  have cC : Continuous c := continuous_const.add (continuous_id.smul continuous_const)
  have maps : MapsTo c (Icc (0:ℝ) 1) O := by
    intro s S
    rw [e]
    refine ⟨?_, gap s S⟩
    exact (convex_ball (0:E) ρ) P Q (sub_nonneg.mpr S.2) S.1 (sub_add_cancel 1 s)
  have line (g : E → ℝ) (s : ℝ)
      (d : DifferentiableAt ℝ g (c s)) (B : ‖fderiv ℝ g (c s)‖ ≤ L) :
      DifferentiableAt ℝ (g ∘ c) s ∧ |deriv (g ∘ c) s| ≤ L * ‖q-p‖ := by
    have d' := d.hasFDerivAt.comp_hasDerivAt s (ce s)
    refine ⟨d'.differentiableAt, ?_⟩
    rw [d'.deriv, ← Real.norm_eq_abs]
    exact ((fderiv ℝ g (c s)).le_opNorm (q-p)).trans
      (mul_le_mul_of_nonneg_right B (norm_nonneg _))
  have face (g : E → ℝ) (h : ∀ x ∈ O, DifferentiableAt ℝ g x ∧ ‖fderiv ℝ g x‖ ≤ L) :
      ContinuousOn (g ∘ c) (Icc (0:ℝ) 1) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t →
        |(g ∘ c) t - (g ∘ c) s| ≤ (L * ‖q-p‖) * (t-s) := by
    have gC : ContinuousOn g O := fun x X => (h x X).1.continuousAt.continuousWithinAt
    have C : ContinuousOn (g ∘ c) (Icc (0:ℝ) 1) := gC.comp cC.continuousOn maps
    refine ⟨C, fun s S t T st => ?_⟩
    rcases eq_or_lt_of_le st with equal | lt
    · subst t
      simp
    have sub : Icc s t ⊆ Icc (0:ℝ) 1 :=
      fun _ Y => ⟨S.1.trans Y.1, Y.2.trans T.2⟩
    have d (u : ℝ) (U : u ∈ Ioo s t) :
        DifferentiableAt ℝ (g ∘ c) u ∧ |deriv (g ∘ c) u| ≤ L * ‖q-p‖ :=
      line g u (h _ (maps (sub (Ioo_subset_Icc_self U)))).1
        (h _ (maps (sub (Ioo_subset_Icc_self U)))).2
    obtain ⟨r,R,Rd⟩ := exists_deriv_eq_slope (g ∘ c) lt (C.mono sub)
      (fun u U => (d u U).1.differentiableWithinAt)
    have dR := (d r R).2
    rw [Rd,abs_div,abs_of_pos (sub_pos.mpr lt)] at dR
    exact (div_le_iff₀ (sub_pos.mpr lt)).mp dR
  obtain ⟨lC, lB⟩ := face lo ld
  obtain ⟨hC, hB⟩ := face hi hd
  have W := actualS1_same_height_two_distinct_contacts_one_chord_slope
    (f ∘ c) (lo ∘ c) (hi ∘ c) 0 1 (L * ‖q-p‖) zero_le_one
    (fc.comp cC.continuousOn maps) lC hC (fun t T => (maps T).2)
    (fun t T l h =>
      let H := fd _ (maps (Ioo_subset_Icc_self T)) l h
      line f t H.1 H.2) lB hB
  have c0 : c 0 = p := by simp [c]
  have c1 : c 1 = q := by simp [c]
  rw [comp_apply,comp_apply,c0,c1,sub_zero,mul_one,abs_sub_comm,norm_sub_rev] at W
  exact W

/-- A common real turn in the actual chart supplies arbitrarily small,
opposite spatial endpoints with this first-order price. The short
chord then lies entirely in the selected original gap and contradicts
the old graph height difference. This formulation does not ask for a
two-sided derivative of the rough arc at the turn. -/
theorem actualS1_original_weak_visible_graph_excludes_true_corner_turn
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ne : u ≠ v)
    (lo hi f : E → ℝ)
    (gap0 : hi 0 - lo 0 = 0)
    (gD : HasFDerivAt (fun x => hi x-lo x) (innerSL ℝ (u-v)) (0:E))
    (contacts : ∀ η > 0, ∃ r > 0,
      let O := ball (0:E) r ∩ {x | lo x < hi x}
      ContinuousOn f O ∧
      (∀ x ∈ O, f x ≠ lo x → f x ≠ hi x →
        DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ 1+η) ∧
      (∀ x ∈ O, DifferentiableAt ℝ lo x ∧ ‖fderiv ℝ lo x‖ ≤ 1+η) ∧
      (∀ x ∈ O, DifferentiableAt ℝ hi x ∧ ‖fderiv ℝ hi x‖ ≤ 1+η))
    (ends : ∀ η > 0, ∀ r > 0, ∃ t ∈ Ioo (0:ℝ) r, ∃ p q : E,
      p ∈ ball 0 r ∧ q ∈ ball 0 r ∧ f p = t ∧ f q = -t ∧
      ‖p-t • u‖ ≤ η*t ∧ ‖q-t • (-v)‖ ≤ η*t) :
    False := by
  obtain ⟨η, η0, num⟩ := WedgeTurn.original_actual_wedge_chord_is_inside_and_short u v hu hv ne
  obtain ⟨r, r0, fC, fD, lD, hD⟩ := contacts η η0
  have near : ∀ᶠ x in 𝓝 (0:E), |hi x-lo x-inner ℝ (u-v) x| ≤ η*‖x‖ := by
    have V := gD.isLittleO.bound η0
    simpa only [gap0,sub_zero,Real.norm_eq_abs,innerSL_apply_apply] using V
  obtain ⟨δ, δ0, D⟩ := Metric.eventually_nhds_iff.mp near
  let s := min r (δ/2)
  have s0 : 0 < s := lt_min r0 (half_pos δ0)
  obtain ⟨t,T,p,q,P,Q,Fp,Fq,Vp,Vq⟩ := ends η η0 s s0
  have ht : 2*t < δ := by
    have E := T.2.trans_le (min_le_right r (δ/2))
    linarith only [E]
  have W (x : E) (X : ‖x‖ ≤ 2*t) : |(hi x-lo x)-inner ℝ (u-v) x| ≤ η*‖x‖ :=
    D (by rw [dist_zero_right]; exact X.trans_lt ht)
  obtain ⟨inside,short⟩ := num t T.1 p q Vp Vq (fun x => hi x-lo x) W
  have L := actualS1_original_two_null_face_contacts_pay_same_weak_chord f lo hi r (1+η) p q
    (ball_subset_ball (min_le_left _ _) P) (ball_subset_ball (min_le_left _ _) Q)
    (fun a A => sub_pos.mp (inside a A)) fC fD lD hD
  exact WedgeTurn.original_wedge_no_turn_from_actual_short_chord t η ‖p-q‖ (f p) (f q)
    T.1 short Fp Fq L

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_original_two_null_face_contacts_pay_same_weak_chord
#print axioms EMClassification.Tod4.actualS1_original_weak_visible_graph_excludes_true_corner_turn
