import TOD2_REALIZATION_KN_ACTUAL_GLOBAL_AXIAL_ROTATION
import TOD2_REALIZATION_KN_TRUE_SPHERE_POLE_CHART_R3
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! Actual regular sphere chart at either signed pole. The southern
Cartesian y-coordinate has the opposite sign, hence both patches
are oriented consistently with original q=-cos θ,φ. -/
namespace EMClassification.KNConverse
open Set
noncomputable section
set_option autoImplicit false

def knOriginalOrientedSpherePoleRead (s:ℝ) (x:KNUnitDirection) : ℝ×ℝ :=
  (x.val 0,s*x.val 1)

def knOriginalOrientedSpherePoleValue (s:ℝ) (z:ℝ×ℝ) : Spatial :=
  originalPoleCartesian s (z.1,s*z.2)

theorem kn_actual_oriented_pole_value_on_unit_sphere
    (s:ℝ) (sign:s=1∨s= -1) (z:ℝ×ℝ) (h:z∈originalPoleDisk) :
    spatialDot (knOriginalOrientedSpherePoleValue s z) (knOriginalOrientedSpherePoleValue s z)=1 := by
  have Hz : (z.1,s*z.2)∈originalPoleDisk := by
    change z.1^2+(s*z.2)^2<1
    change z.1^2+z.2^2<1 at h
    rcases sign with rfl|rfl <;> simpa only [one_mul,neg_one_mul,neg_sq] using h
  have H := kn_original_pole_cartesian_same_unit_sphere s sign (z.1,s*z.2) Hz
  unfold knOriginalOrientedSpherePoleValue spatialDot
  rw [Fin.sum_univ_three]
  simpa only [pow_two] using H

def knOriginalOrientedHemisphere (s:ℝ) (sgn:s=1∨s= -1) :
    OpenPartialHomeomorph KNUnitDirection (ℝ×ℝ) := by
  classical
  let O : Set KNUnitDirection := {n|0<s*n.val 2}
  let T := originalPoleDisk
  let F := knOriginalOrientedSpherePoleRead s
  let H := knOriginalOrientedSpherePoleValue s
  have z0 : (0,0)∈T := by
    change (0:ℝ)^2+0^2<1
    norm_num
  let N : KNUnitDirection := ⟨H (0,0),kn_actual_oriented_pole_value_on_unit_sphere s sgn _ z0⟩
  let G := fun z:ℝ×ℝ=>if h:z∈T then
    (⟨H z,kn_actual_oriented_pole_value_on_unit_sphere s sgn z h⟩ : KNUnitDirection) else N
  have ss : s^2=1 := by rcases sgn with rfl|rfl <;> norm_num
  have n2 (n:KNUnitDirection) : (n.val 0)^2+(n.val 1)^2+(n.val 2)^2=1 := by
    have W := n.property
    unfold spatialDot at W
    rw [Fin.sum_univ_three] at W
    simpa only [pow_two] using W
  have FT (n:KNUnitDirection) (hn:n∈O) : F n∈T := by
    have v : (n.val 2)^2>0 := sq_pos_of_ne_zero (fun h=>by simp [O,h] at hn)
    have E : (s*n.val 1)^2=(n.val 1)^2 := by rw [mul_pow,ss,one_mul]
    change (n.val 0)^2+(s*n.val 1)^2<1
    rw [E]
    linarith [n2 n]
  have GN (z:ℝ×ℝ) (h:z∈T) : (G z).val=H z := by
    simp only [G,dite_eq_left h]
  have GO (z:ℝ×ℝ) (h:z∈T) : G z∈O := by
    change 0<s*((G z).val 2)
    rw [GN z h]
    change 0<s*(s*Real.sqrt (1-z.1^2-(s*z.2)^2))
    have Sq : (s*z.2)^2=z.2^2 := by rw [mul_pow,ss,one_mul]
    change z.1^2+z.2^2<1 at h
    rw [Sq,←mul_assoc,show s*s=1 from by rw [←pow_two,ss],one_mul]
    exact Real.sqrt_pos.2 (by linarith)
  have invL (n:KNUnitDirection) (hn:n∈O) : G (F n)=n := by
    apply Subtype.ext
    rw [GN _ (FT n hn)]
    have S : s*(s*n.val 1)=n.val 1 := by
      rw [←mul_assoc,show s*s=1 from by rw [←pow_two,ss],one_mul]
    have P : 0≤s*n.val 2 := le_of_lt hn
    have Y : 1-(n.val 0)^2-(n.val 1)^2=(s*n.val 2)^2 := by
      rw [mul_pow,ss,one_mul]
      linarith [n2 n]
    funext i
    fin_cases i
    · rfl
    · exact S
    · change s*Real.sqrt (1-(n.val 0)^2-(s*(s*n.val 1))^2)=n.val 2
      rw [S,Y,Real.sqrt_sq P,←mul_assoc,show s*s=1 from by rw [←pow_two,ss],one_mul]
  have invR (z:ℝ×ℝ) (h:z∈T) : F (G z)=z := by
    apply Prod.ext
    · change (G z).val 0=z.1
      rw [GN z h]
      rfl
    · change s*(G z).val 1=z.2
      rw [GN z h]
      change s*(s*z.2)=z.2
      rw [←mul_assoc,show s*s=1 from by rw [←pow_two,ss],one_mul]
  have C (i:Fin 3) : Continuous (fun n:KNUnitDirection=>n.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  refine
    { toPartialEquiv :=
        { toFun := F, invFun := G, source := O, target := T
          map_source' := FT, map_target' := GO, left_inv' := invL, right_inv' := invR }
      open_source := isOpen_lt continuous_const (continuous_const.mul (C 2))
      open_target := kn_original_pole_disk_open
      continuousOn_toFun := ((C 0).prodMk (continuous_const.mul (C 1))).continuousOn
      continuousOn_invFun := ?_ }
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun z:T=>G z.val)
  have A : Continuous (fun z:ℝ×ℝ=>H z) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_const.mul continuous_snd
    · exact continuous_const.mul ((continuous_const.sub (continuous_fst.pow 2)).sub
        ((continuous_const.mul continuous_snd).pow 2)).sqrt
  have E : (fun z:T=>G z.val)=(fun z:T=>
      (⟨H z.val,kn_actual_oriented_pole_value_on_unit_sphere s sgn z.val z.property⟩:KNUnitDirection)) := by
    funext z
    exact Subtype.ext (GN z.val z.property)
  rw [E]
  exact (A.comp continuous_subtype_val).subtype_mk _

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.knOriginalOrientedHemisphere
