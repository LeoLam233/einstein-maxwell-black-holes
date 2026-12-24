import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! C30R §9.1: exact square completion in the genuine exterior
Kerr–Newman model. In both the simple and double-root cases,
a finite increment of physical time cannot reach a root.
The estimates retain the actual rotation shift. -/
namespace EMClassification.KNConverse
open Real
noncomputable section
set_option autoImplicit false

structure Parameters where
  M : ℝ
  spin : ℝ
  charge : ℝ
  mass_pos : 0<M
  subextreme : spin^2+charge^2≤M^2

def gap (P:Parameters) : ℝ := Real.sqrt (P.M^2-P.spin^2-P.charge^2)
def outer (P:Parameters) : ℝ := P.M+gap P
def innerRoot (P:Parameters) : ℝ := P.M-gap P
def radialA (P:Parameters) (r:ℝ) : ℝ := r^2+P.spin^2
def radialDelta (P:Parameters) (r:ℝ) : ℝ := radialA P r-2*P.M*r+P.charge^2
def sigma (P:Parameters) (r s:ℝ) : ℝ := radialA P r-P.spin^2*s
def azimuthB (P:Parameters) (r s:ℝ) : ℝ := (radialA P r)^2-P.spin^2*radialDelta P r*s

theorem kn_original_root_exact_and_nonnegative (P:Parameters) (r:ℝ) :
    radialDelta P r=(r-outer P)*(r - innerRoot P) ∧ 0 ≤ innerRoot P ∧ P.M≤outer P := by
  have h : 0≤P.M^2-P.spin^2-P.charge^2 := by linarith only [P.subextreme]
  have a : (gap P)^2=P.M^2-P.spin^2-P.charge^2 := Real.sq_sqrt h
  have n : 0≤gap P := Real.sqrt_nonneg _
  have b : gap P≤P.M := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) P.mass_pos.le
    nlinarith only [a,sq_nonneg P.spin,sq_nonneg P.charge]
  refine ⟨?_,by unfold innerRoot;linarith only [b],by unfold outer;linarith only [n]⟩
  unfold radialDelta radialA outer innerRoot
  nlinarith only [a]

theorem kn_original_bl_exterior_positivity_and_radial_cap
    (P:Parameters) (r s:ℝ) (hr:outer P<r) (hs:0≤s) (hs₁:s≤1) :
    0<r ∧ 0<radialDelta P r ∧ r^2≤sigma P r s ∧ r^4≤azimuthB P r s ∧
      radialDelta P r≤r^2 := by
  obtain ⟨eq,ki,ko⟩ := kn_original_root_exact_and_nonnegative P r
  have g0 : 0≤gap P := Real.sqrt_nonneg _
  have r0 : 0<r := (P.mass_pos.trans_le ko).trans hr
  have iR : innerRoot P < r := by
    have d : innerRoot P ≤ outer P := by unfold innerRoot outer;linarith only [g0]
    exact d.trans_lt hr
  have d0 : 0<radialDelta P r := by rw [eq];exact mul_pos (sub_pos.mpr hr) (sub_pos.mpr iR)
  have ap : r^2≤radialA P r := by unfold radialA;linarith only [sq_nonneg P.spin]
  have σp : r^2≤sigma P r s := by
    unfold sigma radialA
    nlinarith only [mul_nonneg (sq_nonneg P.spin) (sub_nonneg.mpr hs₁)]
  have Mr : P.M*P.M≤P.M*r := mul_le_mul_of_nonneg_left (ko.trans hr.le) P.mass_pos.le
  have dp : radialDelta P r≤r^2 := by
    unfold radialDelta radialA
    nlinarith only [P.subextreme,Mr,sq_nonneg P.M]
  have Bp : radialA P r*sigma P r s≤azimuthB P r s := by
    have dA : radialDelta P r≤radialA P r := dp.trans ap
    unfold sigma azimuthB
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg P.spin) hs) (sub_nonneg.mpr dA)]
  have R2 : (r^2)*(r^2)≤radialA P r*sigma P r s := mul_le_mul ap σp (sq_nonneg r)
    ((sq_nonneg r).trans ap)
  exact ⟨r0,d0,σp,(by simpa only [←pow_add] using R2.trans Bp),dp⟩

def blPhysicalSquare (P:Parameters) (r s dt dr dθ dφ:ℝ) : ℝ :=
  -(radialDelta P r)/(sigma P r s)*(dt-P.spin*s*dφ)^2+
    (sigma P r s/radialDelta P r)*dr^2+sigma P r s*dθ^2+
    s/(sigma P r s)*(radialA P r*dφ-P.spin*dt)^2

def horizonShift (P:Parameters) (r s:ℝ) : ℝ :=
  P.spin*(radialA P r-radialDelta P r)/azimuthB P r s

theorem kn_original_complete_angular_velocity_square
    (P:Parameters) (r s dt dr dθ dφ:ℝ) (hr:outer P<r) (hs:0≤s) (hs₁:s≤1) :
    sigma P r s*blPhysicalSquare P r s dt dr dθ dφ=
      -(radialDelta P r)*(sigma P r s)^2/(azimuthB P r s)*dt^2+
      (sigma P r s)^2/radialDelta P r*dr^2+(sigma P r s)^2*dθ^2+
      s*azimuthB P r s*(dφ-horizonShift P r s*dt)^2 := by
  obtain ⟨r0,d0,sp,bp,_⟩ := kn_original_bl_exterior_positivity_and_radial_cap P r s hr hs hs₁
  have s0 := (sq_pos_of_pos r0).trans_le sp
  have b0 := (pow_pos r0 4).trans_le bp
  unfold blPhysicalSquare horizonShift
  field_simp [s0.ne',b0.ne',d0.ne']
  unfold sigma azimuthB
  ring

theorem kn_original_actual_time_covector_and_optical_radial_velocity
    (P:Parameters) (r s dr dθ dφ:ℝ) (hr:outer P<r) (hs:0≤s) (hs₁:s≤1)
    (causal:blPhysicalSquare P r s 1 dr dθ dφ≤0) :
    -azimuthB P r s/(sigma P r s*radialDelta P r)<0 ∧
    |dr|≤radialDelta P r/(Real.sqrt (azimuthB P r s)) ∧ |dr|≤1 ∧
    |dr|/(r-outer P)≤1/P.M := by
  obtain ⟨r0,d0,sp,bp,dp⟩ := kn_original_bl_exterior_positivity_and_radial_cap P r s hr hs hs₁
  have s0 := (sq_pos_of_pos r0).trans_le sp
  have B0 := (pow_pos r0 4).trans_le bp
  have T := kn_original_complete_angular_velocity_square P r s 1 dr dθ dφ hr hs hs₁
  have sc := mul_nonpos_of_nonneg_of_nonpos s0.le causal
  rw [T] at sc
  simp only [one_pow,mul_one,neg_mul,neg_div] at sc
  have e : (sigma P r s)^2/radialDelta P r*dr^2≤radialDelta P r*(sigma P r s)^2/azimuthB P r s := by
    have z₀ : 0≤(sigma P r s)^2*dθ^2 := by positivity
    have z₁ : 0≤s*azimuthB P r s*(dφ-horizonShift P r s)^2 := by positivity
    linarith only [sc,z₀,z₁]
  have E : dr^2≤(radialDelta P r)^2/azimuthB P r s := by
    have p := (le_div_iff₀ (div_pos (sq_pos_of_pos s0) d0)).2 (by simpa only [mul_comm] using e)
    refine p.trans_eq ?_
    field_simp [s0.ne',B0.ne',d0.ne']
  have bv : 0<Real.sqrt (azimuthB P r s) := Real.sqrt_pos.2 B0
  have v : |dr|≤radialDelta P r/Real.sqrt (azimuthB P r s) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (div_nonneg d0.le bv.le)
    rw [sq_abs,div_pow,Real.sq_sqrt B0.le]
    exact E
  have sqr : r^2≤Real.sqrt (azimuthB P r s) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) bv.le
    rw [←pow_mul,Real.sq_sqrt B0.le]
    exact bp
  have A : |dr|≤radialDelta P r/r^2 := v.trans (div_le_div_of_nonneg_left d0.le (sq_pos_of_pos r0) sqr)
  have bound : |dr|≤1 := A.trans (by rw [div_le_iff₀ (sq_pos_of_pos r0),one_mul]; exact dp)
  refine ⟨div_neg_of_neg_of_pos (neg_lt_zero.mpr B0) (mul_pos s0 d0),v,bound,?_⟩
  obtain ⟨fact,ri,ro⟩ := kn_original_root_exact_and_nonnegative P r
  refine (div_le_div_of_nonneg_right A (sub_pos.mpr hr).le).trans ?_
  calc
    radialDelta P r/r^2/(r-outer P)=(r - innerRoot P)/r^2 := by
      rw [fact]
      field_simp [(sub_pos.mpr hr).ne',(sq_pos_of_pos r0).ne']
    _ ≤ r/r^2 := div_le_div_of_nonneg_right (sub_le_self _ ri) (sq_nonneg _)
    _ = 1/r := by field_simp [r0.ne']
    _ ≤ 1/P.M := one_div_le_one_div_of_le P.mass_pos (ro.trans hr.le)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_original_root_exact_and_nonnegative
#print axioms EMClassification.KNConverse.kn_original_bl_exterior_positivity_and_radial_cap
#print axioms EMClassification.KNConverse.kn_original_complete_angular_velocity_square
#print axioms EMClassification.KNConverse.kn_original_actual_time_covector_and_optical_radial_velocity
