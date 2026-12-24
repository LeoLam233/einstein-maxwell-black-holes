import integration_tod3.SpinActualOuterWeakGraphDensity
import integration_tod3.SpinActualOuterGraphShiftFrame

/-! The same asymptotic Cartesian metric supplies the chart-invariant
finite-frame bounds needed by the weak E_+ proof. All rates are
zeroth order in the physical induced metric. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem actual_spin_outer_scaled_graph_metric_tends_identity
    {X : Type*} {l : Filter X} (r Λ : X→ℝ)
    (γ h : X→Matrix Ix3 Ix3 ℝ) (V : X→Ix3→ℝ)
    (rp : ∀ᶠ x in l,0<r x) (Λr : Tendsto (fun x=>Λ x/r x) l (𝓝 1))
    (γL : Tendsto γ l (𝓝 1))
    (VL : ∀ i,Tendsto (fun x=>r x*V x i) l (𝓝 0))
    (hSame : ∀ᶠ x in l,∀ i j,Λ x^2*h x i j=γ x i j-Λ x^2*V x i*V x j) :
    Tendsto (fun x=>r x^2 • h x) l (𝓝 1) := by
  have f := Λr.inv₀ (one_ne_zero : (1:ℝ)≠0)
  simp only [inv_one] at f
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

theorem actual_spin_outer_scaled_inverse_tends_identity
    {X : Type*} {l : Filter X} (h : X→Matrix Ix3 Ix3 ℝ)
    (L : Tendsto h l (𝓝 1)) : Tendsto (fun x=>(h x)⁻¹) l (𝓝 1) := by
  let η : Matrix Ix3 Ix3 ℝ := 1
  have C : Continuous (Matrix.det : Matrix Ix3 Ix3 ℝ→ℝ) := continuous_id.matrix_det
  have D := (C.continuousAt.tendsto.comp L).inv₀ (by simp [η] : η.det≠0)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  let N := fun x=>(h x).updateRow j (Pi.single i 1)
  let M := η.updateRow j (Pi.single i 1)
  have NP : Tendsto N l (𝓝 M) := by
    apply tendsto_pi_nhds.mpr
    intro a
    apply tendsto_pi_nhds.mpr
    intro b
    by_cases e:a=j
    · simp only [N,M,Matrix.updateRow_apply,e,ite_true]
      exact tendsto_const_nhds
    · simpa only [N,M,Matrix.updateRow_apply,e,ite_false] using
        (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp L) a)) b
  have J := C.continuousAt.tendsto.comp NP
  have point (A : Matrix Ix3 Ix3 ℝ) :
      A⁻¹ i j=A.det⁻¹*(A.updateRow j (Pi.single i 1)).det := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv]
    change A.det⁻¹*A.adjugate i j=_
    rw [Matrix.adjugate_apply]
  have H : η i j=η.det⁻¹*M.det := by
    have ηI : η⁻¹=η := by
      have J := Matrix.nonsing_inv_mul η (by simp [η] : IsUnit η.det)
      simpa only [show η=(1:Matrix Ix3 Ix3 ℝ) from rfl,Matrix.mul_one] using J
    simpa only [ηI,M] using point η
  change Tendsto (fun x=>(h x)⁻¹ i j) l (𝓝 (η i j))
  rw [H]
  exact (D.mul J).congr fun x=>(point (h x)).symm

theorem actual_spin_outer_frame_dual_norm_same_inverse (h : Matrix Ix3 Ix3 ℝ)
    (d : V3) (sy : ∀ i j,h i j=h j i) (po : ∀ v : V3,v≠0→0<spinPhysicalQuadratic h v) :
    sq3 ((actualSpinFrame h).transpose.mulVec d)=spinPhysicalQuadratic h⁻¹ d := by
  let F := actualSpinFrame h
  let C := actualSpinCoframe h
  have P := actual_spin_coframe_times_inverse_metric h sy po
  change C*h⁻¹=F.transpose at P
  have FC := (actual_spin_coframe_dual_exact h sy po).2
  change F*C=1 at FC
  have H : F*F.transpose=h⁻¹ := by
    rw [←P,←Matrix.mul_assoc,FC,Matrix.one_mul]
  change dot3 (F.transpose.mulVec d) (F.transpose.mulVec d)=_
  rw [actual_spin_transpose_pairing_mulVec,Matrix.mulVec_mulVec,H,actual_spin_physical_quadratic_reads_dot_mulVec]

theorem actual_spin_outer_normalized_native_covector_same_scaled_metric
    (h : Matrix Ix3 Ix3 ℝ) (d : V3) (r N : ℝ) (r₀ : r≠0)
    (hd : IsUnit h.det)
    (sy : ∀ i j,h i j=h j i) (po : ∀ v : V3,v≠0→0<spinPhysicalQuadratic h v) :
    sq3 (N⁻¹ • ((actualSpinFrame h).transpose.mulVec d)) =
      spinPhysicalQuadratic ((r^2 • h)⁻¹) ((r/N) • d) := by
  let a := Units.mk0 (r^2) (pow_ne_zero _ r₀)
  have S := Matrix.inv_smul' (A:=h) a hd
  change (r^2 • h)⁻¹=(r^2)⁻¹ • h⁻¹ at S
  rw [actual_outer_sq3_scale,actual_spin_outer_frame_dual_norm_same_inverse h d sy po,S]
  unfold spinPhysicalQuadratic
  simp only [Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]
  field_simp [r₀]

theorem actual_spin_outer_bounded_cartesian_physical_quadratic
    (g : Matrix Ix3 Ix3 ℝ) (v : V3) (A B : ℝ) (A₀ : 0≤A) (B₀ : 0≤B)
    (h : ∀ i j,|g i j|≤A) (q : ∀ i,|v i|≤B) :
    |spinPhysicalQuadratic g v|≤9*A*B^2 := by
  have C (i j : Ix3) : |g i j*v i*v j|≤A*B^2 := by
    rw [abs_mul,abs_mul,pow_two,←mul_assoc]
    exact mul_le_mul (mul_le_mul (h i j) (q i) (abs_nonneg _) A₀) (q j) (abs_nonneg _) (mul_nonneg A₀ B₀)
  unfold spinPhysicalQuadratic
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _=>(Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _=>C i j)).trans_eq ?_
  simp only [Fin.sum_univ_three]
  ring

#print axioms actual_spin_outer_scaled_graph_metric_tends_identity
#print axioms actual_spin_outer_scaled_inverse_tends_identity
#print axioms actual_spin_outer_frame_dual_norm_same_inverse
#print axioms actual_spin_outer_normalized_native_covector_same_scaled_metric
#print axioms actual_spin_outer_bounded_cartesian_physical_quadratic
end
end EMClassification.Tod3.SpinEnd