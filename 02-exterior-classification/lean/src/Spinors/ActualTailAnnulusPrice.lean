import integration_tod3.SpinCutoffPrice

/-! C30R L5035–46 actual annular weight budget. When the true tail
weight is (1+s)⁻² and the physical T-to-2T shell has O(T)
volume, its inverse-weight mass is O(T³); the actual Dirac cutoff
energy consequently costs O(T⁻¹/²). -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory
open scoped ENNReal
noncomputable section

theorem actual_tail_inverse_weight_mass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : Set X) (hK : MeasurableSet K) (finite : μ K≠∞)
    (s ω : X→ℝ) (mω : Measurable ω)
    (T C : ℝ) (hT : 1≤T) (area : μ.real K≤C*T)
    (window : ∀ x∈K,T≤s x ∧ s x≤2*T)
    (read : ∀ x∈K,ω x=((1+s x)^2)⁻¹) :
    Integrable (fun x=>(ω x)⁻¹) (μ.restrict K) ∧
      (∫ x,(ω x)⁻¹ ∂μ.restrict K)≤9*C*T^3 := by
  let ν := μ.restrict K
  let _ : IsFiniteMeasure ν := ⟨by
    change μ.restrict K univ<∞
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact finite.lt_top⟩
  have H : ∀ᵐ x ∂ν,0≤(ω x)⁻¹ ∧ (ω x)⁻¹≤9*T^2 := by
    filter_upwards [ae_restrict_mem (μ:=μ) hK] with x hx
    have q := window x hx
    rw [read x hx,inv_inv]
    have r : 0≤1+s x := by linarith [q.1]
    have tr : 1+s x≤3*T := by linarith [q.2]
    exact ⟨sq_nonneg _,(pow_le_pow_left₀ r tr 2).trans_eq (by ring)⟩
  have M : Integrable (fun _ : X=>9*T^2) ν := integrable_const _
  have U : Integrable (fun x=>(ω x)⁻¹) ν :=
    M.mono' mω.inv.aestronglyMeasurable
      (H.mono (fun _ h=>show ‖_‖≤_ from (Real.norm_of_nonneg h.1).trans_le h.2))
  refine ⟨U,?_⟩
  have F := integral_mono_ae U M (H.mono (fun _ h=>h.2))
  rw [integral_const] at F
  change (∫ x,(ω x)⁻¹ ∂ν)≤ν.real univ*(9*T^2) at F
  have N : ν.real univ=μ.real K := by
    unfold ν
    rw [Measure.real,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  rw [N] at F
  exact F.trans ((mul_le_mul_of_nonneg_right area (by positivity : 0≤9*T^2)).trans_eq (by ring))

theorem actual_annular_Dirac_energy_sqrt_price {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {ω m e : X→ℝ} {T C D : ℝ}
    (t : 0<T) (w : ∀ x,0<ω x) (wm : Measurable ω) (mm : AEStronglyMeasurable m μ)
    (m₀ : ∀ x,0≤m x) (eM : AEStronglyMeasurable e μ)
    (e₀ : ∀ᵐ x ∂μ,0≤e x ∧ e x≤(4*D^2/T^2)*m x)
    (U : Integrable (fun x=>ω x*(m x)^2) μ)
    (W : Integrable (fun x=>(ω x)⁻¹) μ) (area : (∫ x,(ω x)⁻¹ ∂μ)≤C*T^3) :
    Integrable e μ ∧
      (∫ x,e x ∂μ)≤4*D^2*Real.sqrt ((C/T)*(∫ x,ω x*(m x)^2 ∂μ)) := by
  obtain ⟨i,p⟩ := annular_weighted_cutoff_price t w wm mm U W area
  have c : 0≤4*D^2/T^2 := by positivity
  have I : Integrable e μ := (i.const_mul _).mono' eM
    (e₀.mono (fun _ h=>(Real.norm_of_nonneg h.1).trans_le h.2))
  refine ⟨I,?_⟩
  have a := integral_mono_ae I (i.const_mul (4*D^2/T^2)) (e₀.mono (fun _ h=>h.2))
  rw [integral_const_mul] at a
  have b := Real.le_sqrt_of_sq_le p
  have E : (∫ x,|m x| ∂μ)=∫ x,m x ∂μ :=
    integral_congr_ae (ae_of_all μ (fun x=>abs_of_nonneg (m₀ x)))
  rw [E] at b
  have T₀ : T^2≠0 := (sq_pos_of_pos t).ne'
  have C₀ : 0≤4*D^2 := by positivity
  exact a.trans (by
    have H := mul_le_mul_of_nonneg_left b C₀
    convert H using 1; ring)

#print axioms actual_tail_inverse_weight_mass
#print axioms actual_annular_Dirac_energy_sqrt_price
end
end EMClassification.Tod3.SpinEnd
