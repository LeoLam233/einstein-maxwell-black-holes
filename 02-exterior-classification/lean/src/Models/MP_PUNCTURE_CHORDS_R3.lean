import MODEL_FOUNDATION_R3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace EMClassification
open scoped BigOperators
noncomputable section
set_option maxRecDepth 3500
set_option maxHeartbeats 2400000

def normMPIntercept (x c : Spatial) (a : ℝ) : ℝ :=
  x 1+(a-x 0)/(c 0-x 0)*(c 1-x 1)

theorem norm_mp_waypoint_not_on_center_line
    (x c : Spatial) (a b : ℝ) (ha : x 0<a) (hb : normMPIntercept x c a<b) (s : ℝ) :
    (![a,b,0]:Spatial)≠x+s • (c-x) := by
  intro eq
  have E0 := congrFun eq (0:Fin 3)
  have E1 := congrFun eq (1:Fin 3)
  change a=x 0+s*(c 0-x 0) at E0
  change b=x 1+s*(c 1-x 1) at E1
  have nn : c 0-x 0≠0 := by
    intro h
    rw [h,mul_zero,add_zero] at E0
    exact ha.ne' E0
  have ee : s=(a-x 0)/(c 0-x 0) := (eq_div_iff nn).mpr (by linarith only [E0])
  rw [ee] at E1
  exact hb.ne' E1

theorem norm_mp_chord_avoids_single_center (x q c : Spatial) (hx : x≠c)
    (hq : ∀s:ℝ,q≠x+s • (c-x)) (t : ℝ) :
    x+t • (q-x)≠c := by
  intro H
  have ht : t≠0 := by intro h; rw [h,zero_smul,add_zero] at H; exact hx H
  apply hq (t⁻¹)
  funext i
  have D := congrFun H i
  change x i+t*(q i-x i)=c i at D
  change q i=x i+t⁻¹*(c i-x i)
  field_simp [ht]
  nlinarith only [D]

theorem norm_mp_actual_two_chords {k : ℕ} (p : MPCenters k) (x y : p.Exterior) :
    ∃ q:p.Exterior,∀t:ℝ,
      (∀i,x.val+t • (q.val-x.val)≠p.center i) ∧
      (∀i,y.val+t • (q.val-y.val)≠p.center i) := by
  let a := max (x.val 0) (y.val 0)+1
  let B (i : Fin k) := |normMPIntercept x.val (p.center i) a|+|normMPIntercept y.val (p.center i) a|
  let b := 1+∑i,B i
  let q : Spatial := ![a,b,0]
  have Hx : x.val 0<a := by unfold a; linarith only [le_max_left (x.val 0) (y.val 0)]
  have Hy : y.val 0<a := by unfold a; linarith only [le_max_right (x.val 0) (y.val 0)]
  have R (i : Fin k) : B i<b := by
    have E : B i≤∑j,B j := Finset.single_le_sum (f:=B) (fun j _=>add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
    unfold b
    linarith only [E]
  have Fx (i : Fin k) : normMPIntercept x.val (p.center i) a<b :=
    ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))).trans_lt (R i)
  have Fy (i : Fin k) : normMPIntercept y.val (p.center i) a<b :=
    ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))).trans_lt (R i)
  have Lx (i : Fin k) (s : ℝ) : q≠x.val+s • (p.center i-x.val) :=
    norm_mp_waypoint_not_on_center_line x.val (p.center i) a b Hx (Fx i) s
  have Ly (i : Fin k) (s : ℝ) : q≠y.val+s • (p.center i-y.val) :=
    norm_mp_waypoint_not_on_center_line y.val (p.center i) a b Hy (Fy i) s
  have Hq (i : Fin k) : q≠p.center i := by
    intro E
    apply Lx i 1
    rw [one_smul,E]
    abel
  exact ⟨⟨q,Hq⟩,fun t=>⟨fun i=>norm_mp_chord_avoids_single_center x.val q (p.center i) (x.property i) (Lx i) t,
    fun i=>norm_mp_chord_avoids_single_center y.val q (p.center i) (y.property i) (Ly i) t⟩⟩

theorem norm_mp_actual_harmonic_margin {k : ℕ} (p : MPCenters k) (x : p.Exterior) :
    1≤p.H x ∧ ∀i,p.mass i/Real.sqrt (spatialDot (x.val-p.center i) (x.val-p.center i))≤p.H x := by
  let A (i : Fin k) := p.mass i/Real.sqrt (spatialDot (x.val-p.center i) (x.val-p.center i))
  have h (i : Fin k) : 0≤A i := div_nonneg (p.mass_pos i).le (Real.sqrt_nonneg _)
  change 1≤1+∑i,A i ∧ ∀i,A i≤1+∑j,A j
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>h i)),?_⟩
  intro i
  exact (Finset.single_le_sum (f:=A) (fun j _=>h j) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (by norm_num))

end
end EMClassification
#print axioms EMClassification.norm_mp_actual_two_chords
#print axioms EMClassification.norm_mp_actual_harmonic_margin
