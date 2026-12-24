import integration_tod3.PhysicalRankOne
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! C30R L5345–5357, static complete branch. The inverse acts on the
same physical time and spatial covectors and gives the exact old MP
metric and true Maxwell potential (the center classification is a
separate global assertion). -/
namespace EMClassification.Tod3.Recovery

noncomputable section

def mpScale (N : ℝ) : ℝ := ((1+N)^2)⁻¹

theorem actual_MP_metric_coefficients {N : ℝ} (n : 0<N) :
    -(mpScale N)*N^2=-(1+N⁻¹)⁻¹^2 ∧
      (mpScale N)⁻¹*(N⁻¹)^2=(1+N⁻¹)^2 := by
  unfold mpScale
  have ne : 1+N≠0 := by linarith
  have ve : 1+N⁻¹≠0 := by have p := inv_pos.2 n; linarith
  constructor <;> (field_simp [n.ne',ne,ve]; ring)

theorem actual_MP_Maxwell_potential {N : ℝ→ℝ} {dN t : ℝ}
    (np : 0<N t) (n : HasDerivAt N dN t) :
    HasDerivAt (fun x => (1+(N x)⁻¹)⁻¹) (mpScale (N t)*dN) t := by
  have nz : N t≠0 := np.ne'
  have zz : 1+(N t)⁻¹≠0 := by have p := inv_pos.2 np; linarith
  have ht : HasDerivAt (fun x=>1+(N x)⁻¹) (-(dN/(N t)^2)) t := by
    have q := (n.inv nz).const_add 1
    change HasDerivAt (fun x=>1+(N x)⁻¹) ((-dN)/(N t)^2) t at q
    convert q using 1
    ring
  have h := ht.inv zz
  convert h using 1
  have q : 1+N t≠0 := by linarith
  unfold mpScale
  field_simp [q,nz,zz]
  ring

theorem static_rank_inverse_basic_forms {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E) (dt u : E→ₗ[ℝ] ℝ) (dtT : dt T=1) (uT : u T=0)
    (D : ℝ) (v : E) :
    let w := (1-D) • dt
    let B := EMClassification.StationaryRotation.rankOneInv T w
    dt (B v)=D*dt v ∧ u (B v)=u v := by
  dsimp [EMClassification.StationaryRotation.rankOneInv]
  simp only [map_sub,map_smul,smul_eq_mul,dtT,uT,mul_one,mul_zero,sub_zero]
  constructor
  · ring
  · trivial

/-- The same true magnetic/electric two-form read back under the inverse.
    There is no phase factor left in the static complete case. -/
theorem actual_MP_two_form_inverse {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E) (dt dN : E→ₗ[ℝ] ℝ) (dtT : dt T=1) (dNT : dN T=0)
    (N : ℝ) (v q : E) :
    let D := mpScale N
    let B := EMClassification.StationaryRotation.rankOneInv T ((1-D) • dt)
    dN (B v)*dt (B q)-dN (B q)*dt (B v) =
      D*(dN v*dt q-dN q*dt v) := by
  dsimp only
  rw [(static_rank_inverse_basic_forms T dt dN dtT dNT (mpScale N) v).1,
    (static_rank_inverse_basic_forms T dt dN dtT dNT (mpScale N) v).2,
    (static_rank_inverse_basic_forms T dt dN dtT dNT (mpScale N) q).1,
    (static_rank_inverse_basic_forms T dt dN dtT dNT (mpScale N) q).2]
  ring

#print axioms actual_MP_metric_coefficients
#print axioms actual_MP_Maxwell_potential
#print axioms static_rank_inverse_basic_forms
#print axioms actual_MP_two_form_inverse

end
end EMClassification.Tod3.Recovery
