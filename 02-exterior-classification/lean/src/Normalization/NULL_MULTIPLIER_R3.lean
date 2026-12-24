import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The true C30R L574 radial Stokes weight and its first derivative.
The proof uses punctured disks and the small inner-circle flux, so
no choice of a nonphysical value at the center enters any integral. -/
namespace EMClassification
open Set Filter
open scoped Topology
noncomputable section
set_option maxRecDepth 3400
set_option maxHeartbeats 2200000

def normNullRadialProfile (Z δ u : ℝ) : ℝ := 1-(1+u/Z^2)^(-δ/2)
def normNullRadialCoefficient (Z δ u : ℝ) : ℝ := normNullRadialProfile Z δ u/u

theorem norm_null_radial_profile_derivative {Z δ u : ℝ} (hZ : 0<Z) (hu : 0≤u) :
    HasDerivAt (normNullRadialProfile Z δ)
      (δ/(2*Z^2)*(1+u/Z^2)^(-δ/2-1)) u := by
  have zz : 0<Z^2 := sq_pos_of_pos hZ
  have pos : 0<1+u/Z^2 := by have H := div_nonneg hu zz.le; linarith only [H]
  have hL : HasDerivAt (fun s:ℝ=>1+s/Z^2) (1/Z^2) u := by
    exact ((hasDerivAt_id' u).div_const (Z^2)).const_add 1
  have hP := hL.rpow_const (Or.inl pos.ne') (p:=(-δ/2))
  apply ((hP.const_sub 1)).congr_deriv
  field_simp [zz.ne']

theorem norm_null_radial_coefficient_price {Z δ u : ℝ}
    (hZ : 0<Z) (hδ : 0≤δ) (hδ' : δ≤2) (hu : 0<u) :
    0≤normNullRadialCoefficient Z δ u ∧ normNullRadialCoefficient Z δ u≤(Z^2+u)⁻¹ := by
  let v := 1+u/Z^2
  have zz : 0<Z^2 := sq_pos_of_pos hZ
  have v1 : 1≤v := by unfold v; have h:=div_nonneg hu.le zz.le; linarith only [h]
  have vp : 0<v := zero_lt_one.trans_le v1
  have p1 : v^(-δ/2)≤1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le v1 (by linarith only [hδ] : -δ/2≤0)
  have p2 : v⁻¹≤v^(-δ/2) := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le v1 (by linarith only [hδ'] : -1≤ -δ/2)
  have pos : 0<Z^2+u := add_pos zz hu
  have e : (1-v⁻¹)/u=(Z^2+u)⁻¹ := by
    dsimp [v]
    field_simp [zz.ne',pos.ne',hu.ne']
    ring
  change 0≤(1-v^(-δ/2))/u ∧ (1-v^(-δ/2))/u≤(Z^2+u)⁻¹
  exact ⟨div_nonneg (sub_nonneg.mpr p1) hu.le,(div_le_div_of_nonneg_right (sub_le_sub_left p2 1) hu.le).trans_eq e⟩

theorem norm_null_radial_first_derivative_book {Z δ u : ℝ}
    (hZ : 0<Z) (hu : 0<u) :
    let a := normNullRadialCoefficient Z δ
    DifferentiableAt ℝ a u ∧
    deriv (fun s=>s*a s) u=δ/(2*Z^2)*(1+u/Z^2)^(-δ/2-1) ∧
    u*deriv a u=δ/(2*Z^2)*(1+u/Z^2)^(-δ/2-1)-a u := by
  intro a
  have h := norm_null_radial_profile_derivative (δ:=δ) hZ hu.le
  have D : DifferentiableAt ℝ a u := h.differentiableAt.div differentiableAt_id hu.ne'
  have H : (fun s=>s*a s)=ᶠ[𝓝 u] normNullRadialProfile Z δ := by
    filter_upwards [(isOpen_Ioi.mem_nhds hu : Ioi (0:ℝ)∈𝓝 u)] with s hs
    change s*(normNullRadialProfile Z δ s/s)=_
    field_simp [show s≠0 from ne_of_gt hs]
  have h' := h.congr_of_eventuallyEq H
  have hprod := (hasDerivAt_id' u).mul D.hasDerivAt
  have r := hprod.unique h'
  simp only [one_mul] at r
  exact ⟨D,h'.deriv,by linarith only [r]⟩

end
end EMClassification
#print axioms EMClassification.norm_null_radial_profile_derivative
#print axioms EMClassification.norm_null_radial_coefficient_price
#print axioms EMClassification.norm_null_radial_first_derivative_book
