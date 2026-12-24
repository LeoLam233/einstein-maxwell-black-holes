import integration_tod3.SpinActualSpatialVolumeAtlas
import TOD4_GRAPH_ACTUAL_OUTER_CONFORMAL_FIRST_JET_R4

/-! Preliminary actual end volume requires only the weak graph slope,
before the final differentiated conformal asymptotics. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix MeasureTheory Tod4 SpinClifford
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem actual_spin_outer_scaled_graph_density_tends_one
    {X : Type*} {l : Filter X} (r Λ : X→ℝ)
    (γ h : X→Matrix Ix3 Ix3 ℝ) (V : X→Ix3→ℝ)
    (rp : ∀ᶠ x in l,0<r x) (Λr : Tendsto (fun x=>Λ x/r x) l (𝓝 1))
    (γL : Tendsto γ l (𝓝 1))
    (VL : ∀ i,Tendsto (fun x=>r x*V x i) l (𝓝 0))
    (hSame : ∀ᶠ x in l,∀ i j,Λ x^2*h x i j=γ x i j-Λ x^2*V x i*V x j) :
    Tendsto (fun x=>r x^3*Real.sqrt ((h x).det)) l (𝓝 1) := by
  let G := fun x=>r x^2 • h x
  have f := Λr.inv₀ (one_ne_zero : (1:ℝ)≠0)
  simp only [inv_one] at f
  have H : Tendsto G l (𝓝 1) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have γij : Tendsto (fun x=>γ x i j) l (𝓝 ((1:Matrix Ix3 Ix3 ℝ) i j)) :=
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp γL) i)) j
    have p := ((f.pow 2).mul γij).sub ((VL i).mul (VL j))
    simp only [one_pow,one_mul,mul_zero,sub_zero] at p
    apply p.congr'
    filter_upwards [rp,hSame,Λr.eventually_ne (one_ne_zero : (1:ℝ)≠0)] with x hx E hn
    have L : Λ x≠0 := by
      intro z
      exact hn (by rw [z,zero_div])
    change ((Λ x/r x)⁻¹)^2*γ x i j-(r x*V x i)*(r x*V x j)=r x^2*h x i j
    field_simp [L,hx.ne']
    linear_combination (E i j).symm
  have Det : Continuous (fun h : Matrix Ix3 Ix3 ℝ=>h.det) := continuous_id.matrix_det
  have L := Real.continuous_sqrt.continuousAt.tendsto.comp (Det.continuousAt.tendsto.comp H)
  simp only [Matrix.det_one,Real.sqrt_one] at L
  apply L.congr'
  filter_upwards [rp] with x hx
  change Real.sqrt ((r x^2 • h x).det)=r x^3*Real.sqrt ((h x).det)
  have Z : (r x^2 • h x).det=(r x^3)^2*(h x).det := by
    rw [Matrix.det_smul,Fintype.card_fin]
    ring
  rw [Z,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0≤r x^3)]

theorem actual_spin_outer_scaled_graph_density_late_positive
    {X : Type*} {l : Filter X} (r Λ : X→ℝ)
    (γ h : X→Matrix Ix3 Ix3 ℝ) (V : X→Ix3→ℝ)
    (rp : ∀ᶠ x in l,0<r x) (Λr : Tendsto (fun x=>Λ x/r x) l (𝓝 1))
    (γL : Tendsto γ l (𝓝 1))
    (VL : ∀ i,Tendsto (fun x=>r x*V x i) l (𝓝 0))
    (hSame : ∀ᶠ x in l,∀ i j,Λ x^2*h x i j=γ x i j-Λ x^2*V x i*V x j) :
    ∀ᶠ x in l,(1:ℝ)/2≤r x^3*Real.sqrt ((h x).det) :=
  (actual_spin_outer_scaled_graph_density_tends_one r Λ γ h V rp Λr γL VL hSame).eventually_const_le
    (by norm_num)

#print axioms actual_spin_outer_scaled_graph_density_tends_one
#print axioms actual_spin_outer_scaled_graph_density_late_positive
end
end EMClassification.Tod3.SpinEnd