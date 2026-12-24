import TOD6_OTHER_END_ACTUAL_NORMALIZED_NULL_SUM_DETECTS_LIMITING_SKEW_R4
import TOD6_OTHER_END_ACTUAL_HODGE_IN_SAME_LIMITING_END_FRAME_R4
import TOD6_OTHER_END_ACTUAL_NONCOALESCING_SUM_IS_TIMELIKE
import TOD6_OTHER_END_ACTUAL_CORNER_EIGEN_CONTRACTION_IS_SMALL_R2
import TOD6_OTHER_END_ACTUAL_SKEW_PAIR_CONTRACTION_LOSES_NO_LIMIT_R2
open Set Filter Function
open scoped Topology Matrix BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- Two distinct limits of true normalized corner null lines, with
the four vanishing eigenvalues read from the same physical L and *L,
force precisely the original limiting skew two-form to be zero. -/
theorem other_end_actual_noncoalescing_true_corner_lines_force_skew_limit_zero
    {X : Type*} (l : Filter X) [NeBot l]
    (g F : X → FourMatrix) (Fstar : FourMatrix) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (k m : X → Ix4 → ℝ) (u v : SpaceModel) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v)
    (hG : ∀ i j, Tendsto (fun x => g x i j) l (𝓝 (ηLorentzFour i j)))
    (hI : ∀ i j, Tendsto (fun x => (g x)⁻¹ i j) l (𝓝 (ηLorentzFour⁻¹ i j)))
    (hF : ∀ i j, Tendsto (fun x => F x i j) l (𝓝 (Fstar i j)))
    (hSkew : ∀ i j, Fstar i j = -Fstar j i)
    (hK : ∀ i, Tendsto (fun x => k x i) l (𝓝 (Fin.cases 1 (fun j : Ix3 => u j) i)))
    (hM : ∀ i, Tendsto (fun x => m x i) l (𝓝 (Fin.cases 1 (fun j : Ix3 => v j) i)))
    (α β γ δ : X → ℝ)
    (hα : Tendsto α l (𝓝 0)) (hβ : Tendsto β l (𝓝 0))
    (hγ : Tendsto γ l (𝓝 0)) (hδ : Tendsto δ l (𝓝 0))
    (hαK : ∀ j, ∀ᶠ x in l, ∑ i, k x i*F x i j = α x*(∑ i, k x i*g x i j))
    (hβM : ∀ j, ∀ᶠ x in l, ∑ i, m x i*F x i j = β x*(∑ i, m x i*g x i j))
    (hγK : ∀ j, ∀ᶠ x in l, ∑ i, k x i*physicalPointDual (g x) (F x) s i j = γ x*(∑ i, k x i*g x i j))
    (hδM : ∀ j, ∀ᶠ x in l, ∑ i, m x i*physicalPointDual (g x) (F x) s i j = δ x*(∑ i, m x i*g x i j)) :
    Fstar = 0 := by
  let K : Ix4 → ℝ := Fin.cases 1 (fun j : Ix3 => u j)
  let M' : Ix4 → ℝ := Fin.cases 1 (fun j : Ix3 => v j)
  let D : X → FourMatrix := fun x => physicalPointDual (g x) (F x) s
  have hD := other_end_actual_oriented_hodge_tends_in_same_end_frame l g F ηLorentzFour Fstar s hG hI hF
  have hUF := other_end_actual_small_contractions_pass_to_same_sum_at_limit l F k m Fstar K M' hF hK hM
      (other_end_actual_eigenline_contraction_tends_to_zero l F g k α ηLorentzFour K hG hK hα hαK)
      (other_end_actual_eigenline_contraction_tends_to_zero l F g m β ηLorentzFour M' hG hM hβ hβM)
  have hUD := other_end_actual_small_contractions_pass_to_same_sum_at_limit l D k m
      (physicalPointDual ηLorentzFour Fstar s) K M' hD hK hM
      (other_end_actual_eigenline_contraction_tends_to_zero l D g k γ ηLorentzFour K hG hK hγ hγK)
      (other_end_actual_eigenline_contraction_tends_to_zero l D g m δ ηLorentzFour M' hG hM hδ hδM)
  exact other_end_actual_timelike_limit_column_detects_both_skew_forms Fstar (fun i => K i+M' i)
    s hs hSkew (by
      simpa [K,M',show (1:ℝ)+1=2 by norm_num] using
        other_end_actual_two_distinct_screen_directions_give_timelike_sum u v hu hv hne) hUF hUD

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.other_end_actual_noncoalescing_true_corner_lines_force_skew_limit_zero
