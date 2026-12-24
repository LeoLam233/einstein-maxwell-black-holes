import integration_tod3.RestActualInnerProfileBandBudget

/-! Both genuine inner cutoffs are paid for by a single geometric wide band.
A uniform constant is chosen before the exhaustion index, the physical
original lapse, and the choice of compact face or cylindrical end. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function MeasureTheory Tod4 SpinClifford Recovery
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000

variable {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y}

def RestMassActualEscapingCollar.nativeWideBand (P : RestMassActualEscapingCollar A) (n : ℕ) : Set Y :=
  let a := P.base+(n:ℝ)
  {x | x∈P.U ∧ P.σ x∈Icc (a-1) (a+2)}

def restMassActualNativeCutoffEnergy (A : ActualSpatialMetricAtlas Y) (N φ : Y→ℝ) (x : Y) : ℝ :=
  (N x)^2*restMassActualAtlasCotangentNormSq A φ x

theorem RestMassActualEscapingCollar.nativeWideBand_compact
    (P : RestMassActualEscapingCollar A) (n : ℕ) :
    IsCompact (P.nativeWideBand n) := by
  apply P.compactBand
  · linarith only [show 0≤(n:ℝ) from Nat.cast_nonneg n]
  · linarith

variable [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y] [SecondCountableTopology Y]
  [T2Space Y] [LocallyCompactSpace Y]

theorem RestMassActualEscapingCollar.actual_two_cutoffs_uniform_wide_band_budget
    (P : RestMassActualEscapingCollar A) (hA : RestMassAtlasMetricPositive A) :
    ∃ C : ℝ,0≤C ∧
      ∀ (N : Y→ℝ) (_Nc : Continuous N) (n : ℕ) (d : ℝ), 0≤d →
        (∀ x∈P.nativeWideBand n,restMassActualNativeCutoffEnergy A N P.σ x≤d) →
        ∀ φ ∈ ({P.exhaustionCut n,P.bandCompanion n} : Set (Y→ℝ)),
          Integrable (restMassActualNativeCutoffEnergy A N φ) A.volume ∧
          0≤(∫ x,restMassActualNativeCutoffEnergy A N φ x ∂A.volume) ∧
          (∫ x,restMassActualNativeCutoffEnergy A N φ x ∂A.volume)≤
            C*((A.volume (P.nativeWideBand n)).toReal*d) := by
  obtain ⟨C₁,C₁0,cutD⟩ := rest_mass_actual_rise_has_uniform_derivative_after_affine_scaling
  obtain ⟨C₂,C₂0,compD⟩ := rest_mass_actual_companion_cutoff_support_and_gradient_price
  let C := C₁^2+(2*C₂)^2
  refine ⟨C,add_nonneg (sq_nonneg _) (sq_nonneg _),?_⟩
  intro N Nc n d d0 price φ hφ
  let a := P.base+(n:ℝ)
  let B := P.nativeWideBand n
  let J := {x | x∈P.U ∧ P.σ x∈Icc a (a+1)}
  let _ : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  have Bf : A.volume B≠⊤ := (P.nativeWideBand_compact n).measure_lt_top.ne
  have a0 : P.base-1≤a-1 := by
    dsimp [a]
    linarith only [show 0≤(n:ℝ) from Nat.cast_nonneg n]
  have a1 : a<a+1 := lt_add_of_pos_right a zero_lt_one
  have a12 : a+1+1=a+2 := by ring
  have jB : J⊆B := fun x hx=>⟨hx.1,by
    have H := hx.2
    exact ⟨by linarith only [H.1],by linarith only [H.2]⟩⟩
  have vJ : (A.volume J).toReal≤(A.volume B).toReal :=
    ENNReal.toReal_mono Bf (measure_mono jB)
  have VB : 0≤(A.volume B).toReal*d := mul_nonneg ENNReal.toReal_nonneg d0
  rw [Set.mem_insert_iff,Set.mem_singleton_iff] at hφ
  rcases hφ with hφ | hφ
  · subst φ
    let ψ := fun r=>1-actualMPRadialRise a (a+1) r
    have S : ContDiff ℝ ∞ ψ := contDiff_const.sub (actual_MP_rise_smooth a (a+1))
    have nn (r : ℝ) : 0≤ψ r := by
      have R := actual_MP_rise_mono a (a+1) a1 (le_max_right (a+1) r)
      rw [actual_MP_rise_one a (a+1) _ a1 (le_max_left (a+1) r)] at R
      exact sub_nonneg.mpr R
    have Hbelow (r : ℝ) (hr : r<a) : ψ r=1 := by
      unfold ψ
      rw [actual_MP_rise_zero _ _ _ a1 hr.le,sub_zero]
    have Habove (r : ℝ) (hr : a+1<r) : ψ r=0 := by
      unfold ψ
      rw [actual_MP_rise_one _ _ _ a1 hr.le,sub_self]
    have D (r : ℝ) (_ : r∈Icc a (a+1)) : |deriv ψ r|≤C₁ := by
      have G := ((actual_MP_rise_smooth a (a+1)).differentiable (by simp) r).hasDerivAt
      rw [show deriv ψ r=0-deriv (actualMPRadialRise a (a+1)) r from
        ((hasDerivAt_const r (1:ℝ)).sub G).deriv,zero_sub,abs_neg]
      simpa only [show a+1-a=1 by ring,div_one] using cutD a (a+1) r a1
    have H := P.actual_profile_band_budget N Nc hA ψ a (a+1) 1 C₁ d
      (by linarith only [a0]) a1.le S nn zero_le_one C₁0 Hbelow ⟨0,Habove⟩ D
      (fun x hx=>price x (jB hx))
    change Integrable (restMassActualNativeCutoffEnergy A N (P.exhaustionCut n)) A.volume ∧ _ at H
    refine ⟨H.1,H.2.1,H.2.2.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right vJ d0) (sq_nonneg C₁)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg (2*C₂))) VB)
  · subst φ
    let ψ := fun r=>actualMPRadialRise (a-1) a r*(1-actualMPRadialRise (a+1) (a+2) r)
    have D := compD a (a+1) 1 a1 zero_lt_one
    rw [a12] at D
    have Hbelow (r : ℝ) (hr : r<a-1) : ψ r=0 := D.2.2.2.1 r (fun h=>hr.not_ge h.1)
    have Habove (r : ℝ) (hr : a+2<r) : ψ r=0 := D.2.2.2.1 r (fun h=>hr.not_ge h.2)
    have J := P.actual_profile_band_budget N Nc hA ψ (a-1) (a+2) 0 (2*C₂) d a0 (by linarith)
      D.1 (fun r=>(D.2.1 r).1) le_rfl (by positivity) Hbelow ⟨0,Habove⟩
      (fun r _=>by simpa only [div_one] using D.2.2.2.2 r) price
    change Integrable (restMassActualNativeCutoffEnergy A N (P.bandCompanion n)) A.volume ∧ _ at J
    refine ⟨J.1,J.2.1,J.2.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg C₁)) VB

#print axioms RestMassActualEscapingCollar.nativeWideBand_compact
#print axioms RestMassActualEscapingCollar.actual_two_cutoffs_uniform_wide_band_budget
end
end EMClassification.Tod3.RestHarmonic
