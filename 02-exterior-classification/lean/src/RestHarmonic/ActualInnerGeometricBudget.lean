import integration_tod3.RestActualInnerProfileFamily

/-! Both end mechanisms supply exactly the same two cutoff receipts. On
a cylindrical end decay is read from the actual original lapse; at a
compact face the derivative of the logarithmic radial coordinate is
cancelled by that same lapse vanishing to first order. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function MeasureTheory Tod4 SpinClifford Recovery
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000

variable {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y}

theorem RestMassActualEscapingCollar.real_face_log_coordinate_payment
    (P : RestMassActualEscapingCollar A) (ρ N : Y→ℝ)
    (read : ∀ x∈P.U,ρ x=Real.exp (-P.σ x)) (x : Y) (hx : x∈P.U) :
    restMassActualNativeCutoffEnergy A N P.σ x=
      (N x/ρ x)^2*restMassActualAtlasCotangentNormSq A ρ x := by
  let f := fun s : ℝ=>s
  have d : HasDerivAt f 1 (P.σ x) := hasDerivAt_id' _
  have E := P.paste_actual_native_normSq f 0 x hx d.differentiableAt
  have F := P.real_face_rho_native_cotangent_payment ρ N read f 0 x hx d.differentiableAt
  rw [d.deriv,one_pow,one_mul] at E
  rw [d.deriv,one_pow,mul_one,E] at F
  exact F

variable [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y] [SecondCountableTopology Y]
  [T2Space Y] [LocallyCompactSpace Y]

theorem RestMassActualEscapingCollar.actual_cutoff_energies_from_true_radial_budget
    (P : RestMassActualEscapingCollar A) (hA : RestMassAtlasMetricPositive A)
    (N : Y→ℝ) (Nc : Continuous N) (d : ℕ→ℝ) (d0 : ∀ n,0≤d n)
    (price : ∀ n x,x∈P.nativeWideBand n→ restMassActualNativeCutoffEnergy A N P.σ x≤d n)
    (endCost : Tendsto (fun n=>(A.volume (P.nativeWideBand n)).toReal*d n) atTop (𝓝 0)) :
    ∀ φ : ℕ→Y→ℝ,(∀ n,φ n∈({P.exhaustionCut n,P.bandCompanion n} : Set (Y→ℝ)))→
      (∀ n,Integrable (restMassActualNativeCutoffEnergy A N (φ n)) A.volume) ∧
      Tendsto (fun n=>∫ x,restMassActualNativeCutoffEnergy A N (φ n) x ∂A.volume) atTop (𝓝 0) := by
  obtain ⟨C,_,J⟩ := P.actual_two_cutoffs_uniform_wide_band_budget hA
  intro φ Sel
  have R (n : ℕ) := J N Nc n (d n) (d0 n) (price n) (φ n) (Sel n)
  have B : Tendsto (fun n=>C*((A.volume (P.nativeWideBand n)).toReal*d n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using endCost.const_mul C
  exact ⟨fun n=>(R n).1,tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds B (fun n=>(R n).2.1) (fun n=>(R n).2.2)⟩

theorem RestMassActualEscapingCollar.actual_cylinder_cutoff_energies
    (P : RestMassActualEscapingCollar A) (hA : RestMassAtlasMetricPositive A)
    (N : Y→ℝ) (Nc : Continuous N) (δ : ℕ→ℝ) (δlim : Tendsto δ atTop (𝓝 0))
    (D V : ℝ) (D0 : 0≤D) (_V0 : 0≤V)
    (small : ∀ n x,x∈P.nativeWideBand n→|N x|≤δ n)
    (grad : ∀ n x,x∈P.nativeWideBand n→ restMassActualAtlasCotangentNormSq A P.σ x≤D)
    (vol : ∀ n,(A.volume (P.nativeWideBand n)).toReal≤V) :
    ∀ φ : ℕ→Y→ℝ,(∀ n,φ n∈({P.exhaustionCut n,P.bandCompanion n} : Set (Y→ℝ)))→
      (∀ n,Integrable (restMassActualNativeCutoffEnergy A N (φ n)) A.volume) ∧
      Tendsto (fun n=>∫ x,restMassActualNativeCutoffEnergy A N (φ n) x ∂A.volume) atTop (𝓝 0) := by
  let d := fun n=>δ n^2*D
  have d0 (n : ℕ) : 0≤d n := mul_nonneg (sq_nonneg _) D0
  have T : Tendsto (fun n=>(A.volume (P.nativeWideBand n)).toReal*d n) atTop (𝓝 0) := by
    apply rest_mass_actual_cylindrical_cutoff_energy_price_tends_zero _ δ V D δlim
    intro n
    exact ⟨mul_nonneg ENNReal.toReal_nonneg (d0 n),mul_le_mul_of_nonneg_right (vol n) (d0 n)⟩
  refine P.actual_cutoff_energies_from_true_radial_budget hA N Nc d d0 (fun n x hx=>?_) T
  have hN : N x^2≤δ n^2 := by
    rw [←sq_abs (N x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (small n x hx) 2
  exact mul_le_mul hN (grad n x hx) (rest_mass_actual_cutoff_native_normSq_nonnegative hA P.σ x)
    (sq_nonneg _)

theorem RestMassActualEscapingCollar.actual_compact_face_cutoff_energies
    (P : RestMassActualEscapingCollar A) (hA : RestMassAtlasMetricPositive A)
    (N ρ : Y→ℝ) (Nc : Continuous N) (read : ∀ x∈P.U,ρ x=Real.exp (-P.σ x))
    (D K : ℝ) (D0 : 0≤D)
    (vanish : ∀ x∈P.U,|N x|≤K*ρ x)
    (grad : ∀ x∈P.U,restMassActualAtlasCotangentNormSq A ρ x≤D)
    (vol : Tendsto (fun n=>(A.volume (P.nativeWideBand n)).toReal) atTop (𝓝 0)) :
    ∀ φ : ℕ→Y→ℝ,(∀ n,φ n∈({P.exhaustionCut n,P.bandCompanion n} : Set (Y→ℝ)))→
      (∀ n,Integrable (restMassActualNativeCutoffEnergy A N (φ n)) A.volume) ∧
      Tendsto (fun n=>∫ x,restMassActualNativeCutoffEnergy A N (φ n) x ∂A.volume) atTop (𝓝 0) := by
  let d : ℕ→ℝ := fun _=>K^2*D
  have T : Tendsto (fun n=>(A.volume (P.nativeWideBand n)).toReal*d n) atTop (𝓝 0) := by
    simpa only [d,zero_mul] using vol.mul_const (K^2*D)
  refine P.actual_cutoff_energies_from_true_radial_budget hA N Nc d
    (fun _=>mul_nonneg (sq_nonneg K) D0) (fun _ x hx=>?_) T
  have xU : x∈P.U := hx.1
  have ρ0 : 0<ρ x := (read x xU).symm ▸ Real.exp_pos _
  have N0 : |N x/ρ x|≤K := by
    rw [abs_div,abs_of_pos ρ0,div_le_iff₀ ρ0]
    exact vanish x xU
  have N2 : (N x/ρ x)^2≤K^2 := by
    rw [←sq_abs (N x/ρ x)]
    exact pow_le_pow_left₀ (abs_nonneg _) N0 2
  rw [P.real_face_log_coordinate_payment ρ N read x xU]
  exact mul_le_mul N2 (grad x xU) (rest_mass_actual_cutoff_native_normSq_nonnegative hA ρ x)
    (sq_nonneg _)

#print axioms RestMassActualEscapingCollar.real_face_log_coordinate_payment
#print axioms RestMassActualEscapingCollar.actual_cutoff_energies_from_true_radial_budget
#print axioms RestMassActualEscapingCollar.actual_cylinder_cutoff_energies
#print axioms RestMassActualEscapingCollar.actual_compact_face_cutoff_energies
end
end EMClassification.Tod3.RestHarmonic
