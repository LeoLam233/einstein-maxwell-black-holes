import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_ZERO_TIME_GAUSSIAN_COEFFICIENT_HAS_LINEAR_SCALED_ERROR_IN_EVERY_NATIVE_WORD_R2
import TOD4_DEGENERATE_END_ACTUAL_NH_SAME_NATIVE_DILATION_WORDS_R2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix WedgeEdge
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section

/-- Genuine ordinary words are linear on the actual open
coordinate domain of the two scalar coefficients. -/
theorem actualNH_the_original_ordinary_word_preserves_the_difference_of_its_two_native_coefficients
    (f g : SpaceTimeModel→ℝ) (U : Set SpaceTimeModel) (Uo : IsOpen U)
    (F : ContDiffOn ℝ ∞ f U) (G : ContDiffOn ℝ ∞ g U) (I : List Ix4) :
    EqOn (gncActualOrdinaryWord I (f-g))
      (fun x=>gncActualOrdinaryWord I f x-gncActualOrdinaryWord I g x) U := by
  have smooth (h : SpaceTimeModel→ℝ) (H : ContDiffOn ℝ ∞ h U) (J : List Ix4) :
      ContDiffOn ℝ ∞ (gncActualOrdinaryWord J h) U := by
    induction J with
    | nil => exact H
    | cons i J ih => exact gnc_actual_smooth_partial_on_open _ _ Uo ih i
  induction I with
  | nil => intro x _; rfl
  | cons i I ih =>
    intro x X
    let a := gncActualOrdinaryWord I f
    let b := gncActualOrdinaryWord I g
    have e : gncActualOrdinaryWord I (f-g)=ᶠ[𝓝 x](a-b) :=
      (Uo.eventually_mem X).mono (fun _ Y=>ih Y)
    have U₁ := ((smooth f F I).contDiffAt (Uo.mem_nhds X)).differentiableAt (by simp)
    have U₂ := ((smooth g G I).contDiffAt (Uo.mem_nhds X)).differentiableAt (by simp)
    change fderiv ℝ (gncActualOrdinaryWord I (f-g)) x (eAxis i)=
      fderiv ℝ a x (eAxis i)-fderiv ℝ b x (eAxis i)
    rw [e.fderiv_eq,(U₁.hasFDerivAt.sub U₂.hasFDerivAt).fderiv,_root_.sub_apply]

set_option maxHeartbeats 8600000 in
/-- The whole true Gaussian coefficient, not its substituted
Taylor polynomial, approaches its own zero-time, zero-radial
value by O(ε) in every fixed scaled ordinary derivative.
The actual v oscillation is paid by radial flatness and the
native zero-time coefficient by the genuine shrinking
radial segment. The large time factor is never dismissed. -/
theorem actualNH_the_original_periodic_coefficient_pays_linear_convergence_of_every_true_dilated_word
    (f : SpaceTimeModel→ℝ) (O S V K : Set SpaceTimeModel)
    (Oo : IsOpen O) (Vo : IsOpen V) (SO : S⊆O) (KO : K⊆O) (KC : IsCompact K) (Kv : Convex ℝ K)
    (T : ∀ x∈S,∀ t : ℝ,x+t • eAxis 0∈S) (TO : ∀ x∈O,∀ t : ℝ,x+t • eAxis 0∈O)
    (p : ℝ) (p₀ : 0<p)
    (compact : IsCompact {x∈S|axisRead 0 x∈Icc (0:ℝ) p})
    (seg : ∀ x∈{x∈S|axisRead 0 x∈Icc (0:ℝ) p},
      MapsTo (gncActualRadialSegment x) (Icc (0:ℝ) 1) {x∈S|axisRead 0 x∈Icc (0:ℝ) p})
    (F : ContDiffOn ℝ ∞ f O) (period : ∀ x∈O,f (x+p • eAxis 0)=f x)
    (flatTime : ∀ n : ℕ,gncActualTimeFlatOrder O n f)
    (old : ∀ ε∈Ioo (0:ℝ) 1,MapsTo (actualNHDilation ε) V S)
    (reference : ∀ ε∈Icc (0:ℝ) 1,MapsTo (actualNHReferenceRadialScaleCL ε) V K)
    (r : ℝ) (r₀ : 0≤r) (rad : ∀ x∈V,|axisRead 1 x|≤r) (I : List Ix4) :
    ∃ A≥0,∀ ε∈Ioo (0:ℝ) 1,∀ x∈V,
      |gncActualOrdinaryWord I (f∘actualNHDilation ε) x-
        gncActualOrdinaryWord I (f∘actualNHReferenceRadialScaleCL 0) x|≤A*ε := by
  let H := gncActualGaussianEraseTime
  have HO (q : SpaceTimeModel) (Q : q∈O) : H q∈O := by
    rw [gnc_actual_gaussian_erase_time_is_original_shift]
    exact TO q Q (-axisRead 0 q)
  let b := f-f∘H
  have bC : ContDiffOn ℝ ∞ b O := F.sub (F.comp H.contDiff.contDiffOn HO)
  have bF : ∀ j : ℕ,gncRealSheetVanishBelow O b j :=
    gnc_actual_periodic_minus_same_time_zero_is_radially_flat O Oo f TO flatTime
  have H0 : H (eAxis 0)=0 := by simp [H,gncActualGaussianEraseTime,axisRead,eAxis]
  have period' : ∀ q∈O,b (q+p • eAxis 0)=b q := by
    intro q Q
    change f (q+p • eAxis 0)-f (H (q+p • eAxis 0))=f q-f (H q)
    rw [period q Q,map_add,map_smul,H0,smul_zero,add_zero]
  obtain ⟨C,C₀,Cb⟩ := gnc_actual_original_periodic_flat_words_uniform_radial_price
    O S Oo SO T TO p p₀ compact seg b bC period' bF I (I.length+1)
  obtain ⟨M,M₀,Mb⟩ := actualNH_every_same_true_reference_word_has_linear_radial_scale_error
    f O K V Oo Vo KC Kv KO F reference r r₀ rad I
  refine ⟨C*r^(I.length+1)+M,add_nonneg (mul_nonneg C₀ (pow_nonneg r₀ _)) M₀,?_⟩
  intro ε E x X
  let d := actualNHDilation ε
  let a := actualNHReferenceRadialScaleCL ε
  let e₀ := actualNHReferenceRadialScaleCL 0
  have eI : ε∈Icc (0:ℝ) 1 := ⟨E.1.le,E.2.le⟩
  have dO : MapsTo d V O := (old ε E).mono_right SO
  have dC : ContDiffOn ℝ ∞ d V := by
    have D : (fun x=>gncActualFourQuadrantBoostCL ε⁻¹ x)=d :=
      funext (gnc_actual_four_quadrant_boost_is_same_linear_map ε⁻¹)
    rw [←D]
    exact (gncActualFourQuadrantBoostCL ε⁻¹).contDiff.contDiffOn
  have err := actualNH_same_flat_word_after_dilation_costs_only_one_power ε r C E.1 E.2.le C₀ I x (rad x X)
    b O V Oo Vo dO bC X (Cb _ (old ε E X))
  have diff : b∘d=(f∘d)-(f∘a) := by
    funext q
    change f (d q)-f (H (d q))=f (d q)-f (a q)
    rw [actualNH_physical_zero_time_reference_scale_is_the_true_native_dilation_then_erase_its_time ε q]
  have E' :=
    actualNH_the_original_ordinary_word_preserves_the_difference_of_its_two_native_coefficients
      (f∘d) (f∘a) V Vo (F.comp dC dO) (F.comp a.contDiff.contDiffOn ((reference ε eI).mono_right KO)) I X
  rw [diff,E'] at err
  change |gncActualOrdinaryWord I (f∘d) x-gncActualOrdinaryWord I (f∘e₀) x|≤_
  rw [show gncActualOrdinaryWord I (f∘d) x-gncActualOrdinaryWord I (f∘e₀) x=
    (gncActualOrdinaryWord I (f∘d) x-gncActualOrdinaryWord I (f∘a) x)+
      (gncActualOrdinaryWord I (f∘a) x-gncActualOrdinaryWord I (f∘e₀) x) by ring]
  exact (abs_add_le _ _).trans ((add_le_add err (Mb ε eI x X)).trans_eq (by ring))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualNH_the_original_ordinary_word_preserves_the_difference_of_its_two_native_coefficients
#print axioms EMClassification.Tod4.actualNH_the_original_periodic_coefficient_pays_linear_convergence_of_every_true_dilated_word
