import TOD2_REALIZATION_KN_SIGNED_PHYSICAL_COLLAR_R9
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FunProp

/-! Freeze the original Killing generator at the actual root. Its
radial squared-norm derivative and the actual root normal produce the
surface gravity, including its vanishing exactly at the double root. -/
namespace EMClassification.KNConverse
noncomputable section
set_option autoImplicit false

def actualRootKillingSquare (P:Parameters) (ε s:ℝ) (r:ℝ) : ℝ :=
  signedCollarSquare P ε r s 1 0 0 (P.spin/radialA P (outer P))

theorem kn_actual_frozen_rootKilling_norm_derivative
    (P:Parameters) (ε s:ℝ) (hs:s≤1) :
    HasDerivAt (actualRootKillingSquare P ε s)
      (-(2*outer P-2*P.M)*sigma P (outer P) s/(radialA P (outer P))^2) (outer P) := by
  let r₀ := outer P
  let spin := P.spin
  let Ω := spin/radialA P r₀
  let A := radialA P
  let D := radialDelta P
  let S := fun x=>sigma P x s
  have r0 : 0<r₀ := P.mass_pos.trans_le (kn_original_root_exact_and_nonnegative P r₀).2.2
  have a0 : 0<A r₀ := by unfold A radialA;positivity
  have s0 : 0<S r₀ := by
    unfold S sigma radialA
    nlinarith only [sq_pos_of_pos r0,mul_nonneg (sq_nonneg P.spin) (sub_nonneg.mpr hs)]
  have z : D r₀=0 := by
    unfold D
    rw [(kn_original_root_exact_and_nonnegative P r₀).1]
    change (r₀-r₀)*(r₀-innerRoot P)=0
    ring
  have hR : HasDerivAt (fun x:ℝ=>x^2) (2*r₀) r₀ := by
    simpa using (hasDerivAt_pow 2 r₀)
  have hA : HasDerivAt A (2*r₀) r₀ := hR.add_const _
  have hD : HasDerivAt D (2*r₀-2*P.M) r₀ := by
    have l : HasDerivAt (fun x:ℝ=>2*P.M*x) (2*P.M) r₀ := by
      simpa only [id,mul_one] using (hasDerivAt_id r₀).const_mul (2*P.M)
    have J : HasDerivAt (fun x:ℝ=>A x-2*P.M*x) (2*r₀-2*P.M) r₀ :=
      HasDerivAt.sub hA l
    exact J.add_const (P.charge^2)
  have hS : HasDerivAt S (2*r₀) r₀ := hA.sub_const _
  let eta := 1-spin*s*Ω
  let xi := fun x=>A x*Ω-spin
  have m : xi r₀=0 := by
    unfold xi Ω
    change radialA P r₀*(spin/radialA P r₀)-spin=0
    field_simp [show radialA P r₀≠0 from a0.ne']
    ring
  have b : eta=S r₀/A r₀ := by
    unfold eta S sigma Ω spin A
    field_simp [show radialA P r₀≠0 from a0.ne']
  have inv := hS.inv s0.ne'
  have etaD := inv.const_mul (eta^2)
  have xd0 : HasDerivAt (fun x=>A x*Ω) (2*r₀*Ω) r₀ := hA.mul_const Ω
  have xd : HasDerivAt xi (2*r₀*Ω) r₀ := xd0.sub_const spin
  have xiD : HasDerivAt (fun x=> (xi x)^2) 0 r₀ := by
    have L := HasDerivAt.mul xd xd
    rw [m,mul_zero,zero_mul,add_zero] at L
    change HasDerivAt (fun x=>xi x*xi x) 0 r₀ at L
    simpa only [pow_two] using L
  have negD : HasDerivAt (fun x=>-D x) (-(2*r₀-2*P.M)) r₀ := HasDerivAt.neg hD
  have part1 := HasDerivAt.mul negD etaD
  have part2 := HasDerivAt.mul (inv.const_mul s) xiD
  let H := HasDerivAt.add part1 part2
  have read :
      actualRootKillingSquare P ε s =
        fun x=>-D x*(eta^2*(S x)⁻¹)+(s*(S x)⁻¹)*(xi x)^2 := by
    funext x
    unfold actualRootKillingSquare signedCollarSquare eta xi Ω spin A D S
    simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero,mul_one]
    ring
  rw [read]
  apply H.congr_deriv
  rw [z,m]
  simp only [neg_zero, zero_mul, mul_zero, add_zero, zero_pow (by decide : (2:ℕ)≠0)]
  rw [b]
  change -(2*r₀-2*P.M)*((S r₀/A r₀)^2*(S r₀)⁻¹)=
    -(2*r₀-2*P.M)*S r₀/(A r₀)^2
  field_simp [a0.ne',s0.ne']

theorem kn_actual_signed_surface_gravity_from_frozen_generator
    (P:Parameters) (ε s:ℝ) (hs:s≤1) :
    -(ε*radialA P (outer P)/sigma P (outer P) s)/2 *
      deriv (actualRootKillingSquare P ε s) (outer P) =
      ε*(outer P-innerRoot P)/(2*radialA P (outer P)) := by
  have r0 : 0<outer P := P.mass_pos.trans_le (kn_original_root_exact_and_nonnegative P (outer P)).2.2
  have A0 : 0<radialA P (outer P) := by unfold radialA; positivity
  have S0 : 0<sigma P (outer P) s := by
    unfold sigma radialA
    nlinarith only [sq_pos_of_pos r0,mul_nonneg (sq_nonneg P.spin) (sub_nonneg.mpr hs)]
  rw [(kn_actual_frozen_rootKilling_norm_derivative P ε s hs).deriv]
  field_simp [A0.ne',S0.ne']
  unfold outer innerRoot
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_frozen_rootKilling_norm_derivative
#print axioms EMClassification.KNConverse.kn_actual_signed_surface_gravity_from_frozen_generator
