import integration_tod3.SpinActualOuterWeakSameSlope
import integration_tod3.SpinActualOuterTrueEPlusConnected
import TOD4_GRAPH_ACTUAL_OUTER_S0_SAME_REGISTERED_RANK_ONE_METRIC_R6

/-! The actual spin frame sees the same normalized horizontal metric
and the same Killing shift. In C30R L4484–90 and L4526–29 the shift
is small before the strong improvement of the height: its invariant
squared size divided by N² is exactly 1−(Λ/N)². -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000

theorem actual_outer_same_horizontal_rank_one_scaled_limit
    {X : Type*} {l : Filter X} (r Λ : X→ℝ)
    (h G γ : X→Matrix Ix3 Ix3 ℝ) (V : X→V3)
    (rp : ∀ᶠ x in l,0<r x)
    (Λr : Tendsto (fun x=>Λ x/r x) l (𝓝 1))
    (g : Tendsto γ l (𝓝 1))
    (v : ∀ i,Tendsto (fun x=>r x*V x i) l (𝓝 0))
    (matrix : ∀ᶠ x in l,∀ i j,h x i j=G x i j-V x i*V x j ∧ Λ x^2*G x i j=γ x i j) :
    Tendsto (fun x=>r x^2 • h x) l (𝓝 1) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have inv := Λr.inv₀ (one_ne_zero : (1:ℝ)≠0)
  simp only [inv_one] at inv
  have gi := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp g i) j
  have L := (((inv.pow 2).mul gi).sub ((v i).mul (v j)))
  simp only [one_pow,one_mul,zero_mul,sub_zero] at L
  apply L.congr'
  filter_upwards [rp,matrix,Λr.eventually_ne (one_ne_zero : (1:ℝ)≠0)] with x r₀ M hΛ
  have Λ₀ : Λ x≠0 := fun E=>hΛ (by rw [E,zero_div])
  obtain ⟨a,b⟩ := M i j
  change (Λ x/r x)⁻¹^2*γ x i j-(r x*V x i)*(r x*V x j)=r x^2*h x i j
  rw [←b,a]
  field_simp [r₀.ne',Λ₀]


theorem actual_outer_same_registered_shift_norm_small
    {X : Type*} {l : Filter X} (r Λ N : X→ℝ)
    (h : X→Matrix Ix3 Ix3 ℝ) (shift : X→V3)
    (Λr : Tendsto (fun x=>Λ x/r x) l (𝓝 1))
    (Nr : Tendsto (fun x=>N x/r x) l (𝓝 1))
    (geometry : ∀ᶠ x in l,0<r x ∧
      (∀ i j,h x i j=h x j i) ∧
      (∀ Y : V3,Y≠0→0<spinPhysicalQuadratic (h x) Y) ∧
      spinPhysicalQuadratic (h x) (shift x)-N x^2= -(Λ x)^2) :
    Tendsto (fun x=>sq3 ((N x)⁻¹ • ((actualSpinCoframe (h x)).mulVec (shift x)))) l (𝓝 0) := by
  have L := (Λr.div Nr (one_ne_zero : (1:ℝ)≠0)).pow 2
  simp only [div_one,one_pow] at L
  have P := L.const_sub (1:ℝ)
  simp only [sub_self] at P
  apply P.congr'
  filter_upwards [geometry,Nr.eventually_ne (one_ne_zero : (1:ℝ)≠0)] with x H ne
  have N₀ : N x≠0 := fun E=>ne (by rw [E,zero_div])
  have hF := actual_spin_physical_frame_norm_same_metric (h x) (shift x) H.2.1 H.2.2.1
  rw [show sq3 ((N x)⁻¹ • ((actualSpinCoframe (h x)).mulVec (shift x)))=
    (N x)⁻¹^2*sq3 ((actualSpinCoframe (h x)).mulVec (shift x)) by
      simp only [sq3,dot3,Pi.smul_apply,smul_eq_mul]
      ring,hF]
  rw [show spinPhysicalQuadratic (h x) (shift x)=N x^2-(Λ x)^2 by linarith only [H.2.2.2]]
  change 1-((Λ x/r x)/(N x/r x))^2=(N x)⁻¹^2*(N x^2-(Λ x)^2)
  field_simp [H.1.ne',N₀]

#print axioms actual_outer_same_horizontal_rank_one_scaled_limit
#print axioms actual_outer_same_registered_shift_norm_small
end
end EMClassification.Tod3.SpinEnd