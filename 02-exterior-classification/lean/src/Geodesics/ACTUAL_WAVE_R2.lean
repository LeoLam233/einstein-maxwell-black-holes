import GEODESIC_ACTUAL_JOINT_FIRST_R2
import GEODESIC_ACTUAL_LEG_C1

open Set Function Filter
open scoped Topology
namespace EMClassification
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def jetPoly (x v a : E) (e : ℝ) := x + e • v + (e^2/2) • a

theorem jetPoly_deriv (x v a : E) (e : ℝ) :
    HasDerivAt (jetPoly x v a) (v + e • a) e := by
  have h : HasDerivAt (fun s : ℝ => s^2/2) e e := by
    convert ((hasDerivAt_id' e).pow 2).div_const 2 using 1
    ring
  exact (ActualJet2.affine x v e).first.add (h.smul_const a)

theorem jetPoly_second (x v a : E) : ActualJet2 (jetPoly x v a) 0 v a := by
  have he : deriv (jetPoly x v a) = (fun e => v + e • a) :=
    funext fun e => (jetPoly_deriv x v a e).deriv
  refine ⟨by simpa only [zero_smul,add_zero] using jetPoly_deriv x v a 0,
    Eventually.of_forall fun s => (jetPoly_deriv x v a s).differentiableAt,?_⟩
  rw [he]
  exact (ActualJet2.affine v a 0).first

def remJet (c : ℝ → E) (x v a : E) := c - jetPoly x v a

structure FlatJet (r : ℝ → E) : Prop where
  val : r 0 = 0
  jet : ActualJet2 r 0 0 0

theorem remJet_flat {c : ℝ → E} {x v a : E} (h : ActualJet2 c 0 v a) (h₀ : c 0 = x) :
    FlatJet (remJet c x v a) := by
  have p := jetPoly_second x v a
  refine ⟨by simp [remJet,jetPoly,h₀],?_,?_,?_⟩
  · simpa only [sub_self,remJet] using h.first.sub p.first
  · exact (h.near.and p.near).mono fun _ hs => hs.1.sub hs.2
  have hd := h.second.sub p.second
  rw [sub_self] at hd
  exact hd.congr_of_eventuallyEq ((h.near.and p.near).mono
    fun _ hs => (hs.1.hasDerivAt.sub hs.2.hasDerivAt).deriv)

def wave (x v a : ℝ → E) (α β : ℝ → ℝ) (l r : ℝ → E) (e t : ℝ) :=
  jetPoly (x t) (v t) (a t) e + α t • l e + β t • r e

def waveDot (v a : ℝ → E) (α β : ℝ → ℝ) (l r : ℝ → E) (e t : ℝ) :=
  v t + e • a t + α t • deriv l e + β t • deriv r e

variable {x v a l r : ℝ → E} {α β : ℝ → ℝ} {t : ℝ}

theorem wave_at_zero (hl : FlatJet l) (hr : FlatJet r) (x v a : ℝ → E) (α β : ℝ → ℝ) (t : ℝ) :
    wave x v a α β l r 0 t = x t := by simp [wave,jetPoly,hl.val,hr.val]

theorem waveDot_at_zero (hl : FlatJet l) (hr : FlatJet r) (v a : ℝ → E) (α β : ℝ → ℝ) (t : ℝ) :
    waveDot v a α β l r 0 t = v t := by simp [waveDot,hl.jet.first.deriv,hr.jet.first.deriv]

theorem wave_param_deriv (hl : FlatJet l) (hr : FlatJet r) (x v a : ℝ → E) (α β : ℝ → ℝ) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ t : ℝ,
      HasDerivAt (fun s => wave x v a α β l r s t) (waveDot v a α β l r e t) e := by
  filter_upwards [hl.jet.near,hr.jet.near] with e he he' t
  exact ((jetPoly_deriv (x t) (v t) (a t) e).add (he.hasDerivAt.const_smul (α t))).add
    (he'.hasDerivAt.const_smul (β t))

theorem wave_joint (hl : FlatJet l) (hr : FlatJet r)
    (hx : ContinuousWithinAt x (Icc (0:ℝ) 1) t) (hv : ContinuousWithinAt v (Icc (0:ℝ) 1) t)
    (ha : ContinuousWithinAt a (Icc (0:ℝ) 1) t) (hα : ContinuousWithinAt α (Icc (0:ℝ) 1) t)
    (hβ : ContinuousWithinAt β (Icc (0:ℝ) 1) t) :
    JointFirst (wave x v a α β l r) t (v t) ∧
    JointFirst (waveDot v a α β l r) t (a t) := by
  have hid := JointFirst.of_param (hasDerivAt_id' (0:ℝ)) t
  have hq : HasDerivAt (fun s : ℝ => s^2/2) 0 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).pow 2).div_const 2
  have h := ((((JointFirst.of_time hx).add (hid.smul (JointFirst.of_time hv))).add
    ((JointFirst.of_param hq t).smul (JointFirst.of_time ha))).add
    ((JointFirst.of_time hα).smul (JointFirst.of_param hl.jet.first t))).add
    ((JointFirst.of_time hβ).smul (JointFirst.of_param hr.jet.first t))
  have h' := (((JointFirst.of_time hv).add (hid.smul (JointFirst.of_time ha))).add
    ((JointFirst.of_time hα).smul (JointFirst.of_param hl.jet.second t))).add
    ((JointFirst.of_time hβ).smul (JointFirst.of_param hr.jet.second t))
  simp only [smul_zero,zero_smul,one_smul,zero_add,add_zero] at h h'
  exact ⟨h,h'⟩

theorem wave_time_deriv (hx : LegC1 x) (hv : LegC1 v) (ha : LegC1 a) (l r : ℝ → E)
    (e t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (wave x v a (fun u => 1-u) id l r e)
      (wave (deriv x) (deriv v) (deriv a) (fun _ => -1) (fun _ => 1) l r e t) t :=
  ((((hx.diff t ht).hasDerivAt.add ((hv.diff t ht).hasDerivAt.const_smul e)).add
    ((ha.diff t ht).hasDerivAt.const_smul (e^2/2))).add
    (((hasDerivAt_id' t).const_sub (1:ℝ)).smul_const (l e))).add
    ((hasDerivAt_id' t).smul_const (r e))

end
end EMClassification
#print axioms EMClassification.jetPoly_deriv
#print axioms EMClassification.jetPoly_second
#print axioms EMClassification.remJet_flat
#print axioms EMClassification.wave_at_zero
#print axioms EMClassification.waveDot_at_zero
#print axioms EMClassification.wave_param_deriv
#print axioms EMClassification.wave_joint
#print axioms EMClassification.wave_time_deriv
