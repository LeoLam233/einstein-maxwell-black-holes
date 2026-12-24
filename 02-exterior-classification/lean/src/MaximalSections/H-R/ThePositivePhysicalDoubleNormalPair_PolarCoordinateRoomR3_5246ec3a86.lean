import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- On the physical positive wedge the original radial and logarithmic
time read exactly r=sqrt(AB), t=(log A−log B)/(2κ), without square
roots in the angular variables. The coordinate room never uses a
nonphysical copy of a virtual corner. -/
def c30rTod5ActualPositiveNormalPolarRoom (κ:ℝ)(kp:0<κ) :
    OpenPartialHomeomorph (ℝ×ℝ) (ℝ×ℝ) where
  toFun z:=(z.1*Real.exp (κ*z.2),z.1*Real.exp (-(κ*z.2)))
  invFun z:=(Real.sqrt (z.1*z.2),(Real.log z.1-Real.log z.2)/(2*κ))
  source:=Ioi 0×ˢ(univ:Set ℝ)
  target:=Ioi 0×ˢIoi 0
  map_source' z h:=⟨mul_pos h.1 (Real.exp_pos _),mul_pos h.1 (Real.exp_pos _)⟩
  map_target' z h:=⟨Real.sqrt_pos.mpr (mul_pos h.1 h.2),mem_univ _⟩
  left_inv' z h:=by
    obtain ⟨r,t⟩:=z
    have rp:0<r:=h.1
    have mul:(r*Real.exp (κ*t))*(r*Real.exp (-(κ*t)))=r^2:=by
      calc
        _=r^2*(Real.exp (κ*t)*Real.exp (-(κ*t))):=by ring
        _=r^2:=by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
    refine Prod.ext (by change Real.sqrt ((r*Real.exp (κ*t))*(r*Real.exp (-(κ*t))))=r;rw [mul,Real.sqrt_sq rp.le]) ?_
    change (Real.log (r*Real.exp (κ*t))-Real.log (r*Real.exp (-(κ*t))))/(2*κ)=t
    rw [Real.log_mul rp.ne' (Real.exp_pos _).ne',Real.log_mul rp.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
    field_simp [kp.ne'] <;>ring
  right_inv' z h:=by
    obtain ⟨A,B⟩:=z
    have ap:0<A:=h.1
    have bp:0<B:=h.2
    let r:=Real.sqrt (A*B)
    let s:=(Real.log A-Real.log B)/(2*κ)
    have rp:0<r:=Real.sqrt_pos.mpr (mul_pos ap bp)
    have logs:Real.log r=(Real.log A+Real.log B)/2:=by
      dsimp only [r]
      rw [Real.log_sqrt (mul_pos ap bp).le,Real.log_mul ap.ne' bp.ne']
    have a:κ*s=(Real.log A-Real.log B)/2:=by dsimp only [s];field_simp [kp.ne']
    change (r*Real.exp (κ*s),r*Real.exp (-(κ*s)))=(A,B)
    refine Prod.ext ?_ ?_
    · calc
        _=Real.exp (Real.log r+κ*s):=by rw [Real.exp_add,Real.exp_log rp]
        _=Real.exp (Real.log A):=congrArg Real.exp (by rw [logs,a];ring)
        _=A:=Real.exp_log ap
    · calc
        _=Real.exp (Real.log r+ -(κ*s)):=by rw [Real.exp_add,Real.exp_log rp]
        _=Real.exp (Real.log B):=congrArg Real.exp (by rw [logs,a];ring)
        _=B:=Real.exp_log bp
  open_source:=isOpen_Ioi.prod isOpen_univ
  open_target:=isOpen_Ioi.prod isOpen_Ioi
  continuousOn_toFun:=by fun_prop
  continuousOn_invFun:=by
    have a:MapsTo (Prod.fst:ℝ×ℝ→ℝ) (Ioi (0:ℝ)×ˢIoi (0:ℝ)) ({0}ᶜ:Set ℝ):=fun _ h=>h.1.ne'
    have b:MapsTo (Prod.snd:ℝ×ℝ→ℝ) (Ioi (0:ℝ)×ˢIoi (0:ℝ)) ({0}ᶜ:Set ℝ):=fun _ h=>h.2.ne'
    exact (Real.continuous_sqrt.comp (continuous_fst.mul continuous_snd)).continuousOn.prodMk
      (((Real.continuousOn_log.comp continuous_fst.continuousOn a).sub
        (Real.continuousOn_log.comp continuous_snd.continuousOn b)).div_const (2*κ))

theorem c30rTod5_the_original_positive_lorentz_normal_polar_room_and_its_logarithmic_inverse_are_smooth_in_the_same_two_real_physical_columns
    (κ:ℝ)(kp:0<κ):
    let e:=c30rTod5ActualPositiveNormalPolarRoom κ kp
    ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target:=by
  intro e
  refine ⟨?_,?_⟩
  · change ContDiff ℝ ∞ (fun z:ℝ×ℝ=>(z.1*Real.exp (κ*z.2),z.1*Real.exp (-(κ*z.2))))
    fun_prop
  · intro z hz
    have a:0<z.1:=hz.1
    have b:0<z.2:=hz.2
    have sa:ContDiffAt ℝ ∞ Real.sqrt (z.1*z.2):=Real.contDiffAt_sqrt (mul_pos a b).ne'
    have la:ContDiffAt ℝ ∞ Real.log z.1:=Real.contDiffAt_log.mpr a.ne'
    have lb:ContDiffAt ℝ ∞ Real.log z.2:=Real.contDiffAt_log.mpr b.ne'
    have p:ContDiffAt ℝ ∞ (fun z:ℝ×ℝ=>z.1*z.2) z:=contDiff_fst.contDiffAt.mul contDiff_snd.contDiffAt
    exact ((sa.comp z p).prodMk (((la.comp z contDiff_fst.contDiffAt).sub
      (lb.comp z contDiff_snd.contDiffAt)).div_const (2*κ))).contDiffWithinAt

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5ActualPositiveNormalPolarRoom
#print axioms EMClassification.Tod4.c30rTod5_the_original_positive_lorentz_normal_polar_room_and_its_logarithmic_inverse_are_smooth_in_the_same_two_real_physical_columns
