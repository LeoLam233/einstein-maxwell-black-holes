import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_INVERSE_METRIC_PAIR_PRICES_PAY_THEIR_SAME_DEGENERATE_GRAPH_NORMAL_PRESSURE

namespace EMClassification.Tod4
open Set Function
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inverse Lorentz metric is nonnegative on covectors
annihilating the same timelike vertical. Thus the physical pressure
is concave along the oriented affine slice of conormals evaluating
to one on that vertical. -/
theorem actualGraph_physical_normalized_conormal_chord_keeps_the_same_pressure_margin
    (B : E→L[ℝ]E→L[ℝ]ℝ) (w : E→L[ℝ]ℝ) (a b : E)
    (sym : ∀ x y,B x y=B y x) (screen : ∀ d,w d=0→0≤B d d)
    (wa : w a=1) (wb : w b=1) (p t : ℝ) (t₀ : 0≤t) (t₁ : t≤1)
    (P : p≤ -B a a) (Q : p≤ -B b b) :
    let c := (1-t)•a+t•b
    w c=1 ∧ p≤ -B c c := by
  intro c
  have wdiff : w (a-b)=0 := by rw [map_sub,wa,wb,sub_self]
  have side : 0≤B (a-b) (a-b) := screen _ wdiff
  have T : 0≤1-t := sub_nonneg.mpr t₁
  have id : -B c c=(1-t)*(-B a a)+t*(-B b b)+(t*(1-t))*B (a-b) (a-b) := by
    dsimp only [c]
    simp only [map_sub,map_add,map_smul,_root_.sub_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    rw [sym b a]
    ring
  constructor
  · dsimp only [c]
    rw [map_add,map_smul,map_smul,wa,wb,smul_eq_mul,smul_eq_mul]
    ring
  · rw [id]
    have q := add_le_add (mul_le_mul_of_nonneg_left P T) (mul_le_mul_of_nonneg_left Q t₀)
    have nn : 0≤(t*(1-t))*B (a-b) (a-b) := mul_nonneg (mul_nonneg t₀ T) side
    linarith only [q,nn]

set_option maxHeartbeats 1700000 in
/-- In the smaller real graph room one may evaluate a difference
quotient at a common inverse metric: each endpoint can come from
its own nearby chart event, and any convex chord then has the same
positive pressure margin. No derivative of a graph along the chord
or separate chord ellipticity is assumed. -/
theorem actualGraph_same_tilted_room_pays_every_chord_from_two_actual_nearby_inverse_metrics_and_their_endpoint_angle_bounds
    (B B₀ B₁ : E→L[ℝ]E→L[ℝ]ℝ) (w : E→L[ℝ]ℝ) (a b : E)
    (sym : ∀ x y,B x y=B y x) (screen : ∀ d,w d=0→0≤B d d)
    (wa : w a=1) (wb : w b=1) (p M δ t : ℝ)
    (p₀ : 0<p) (M₀ : 0≤M) (hδ : 0≤δ) (cost : δ*M^2≤p/2)
    (aM : ‖a‖≤M) (bM : ‖b‖≤M)
    (t₀ : 0≤t) (t₁ : t≤1)
    (d₀ : ‖B-B₀‖≤δ) (d₁ : ‖B-B₁‖≤δ)
    (P : p≤ -B₀ a a) (Q : p≤ -B₁ b b) :
    let c := (1-t)•a+t•b
    w c=1 ∧ p/2≤ -B c c ∧ 0< -B c c ∧ ‖c‖≤M := by
  intro c
  have err (C : E→L[ℝ]E→L[ℝ]ℝ) (u : E) (U : ‖u‖≤M) (d : ‖B-C‖≤δ) :
      |B u u-C u u|≤p/2 := by
    have quo : ‖(B-C) u u‖≤‖B-C‖*‖u‖*‖u‖ :=
      (((B-C) u).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right ((B-C).le_opNorm u) (norm_nonneg _))
    have m₁ : ‖B-C‖*‖u‖*‖u‖≤δ*M*M :=
      mul_le_mul (mul_le_mul d U (norm_nonneg _) hδ) U (norm_nonneg _) (mul_nonneg hδ M₀)
    have E : ‖(B-C) u u‖=|B u u-C u u| := by rw [Real.norm_eq_abs]; rfl
    have E' : δ*M*M≤p/2 := by simpa only [pow_two,mul_assoc] using cost
    exact E ▸ (quo.trans (m₁.trans E'))
  have Pa : p/2≤ -B a a := by linarith only [P,(abs_le.mp (err B₀ a aM d₀)).2]
  have Pb : p/2≤ -B b b := by linarith only [Q,(abs_le.mp (err B₁ b bM d₁)).2]
  have T : 0≤1-t := sub_nonneg.mpr t₁
  have C := actualGraph_physical_normalized_conormal_chord_keeps_the_same_pressure_margin
    B w a b sym screen wa wb (p/2) t t₀ t₁ Pa Pb
  refine ⟨C.1,C.2,(half_pos p₀).trans_le C.2,?_⟩
  calc
    _≤‖(1-t)•a‖+‖t•b‖ := norm_add_le _ _
    _=(1-t)*‖a‖+t*‖b‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg T,abs_of_nonneg t₀]
    _≤(1-t)*M+t*M := add_le_add (mul_le_mul_of_nonneg_left aM T) (mul_le_mul_of_nonneg_left bM t₀)
    _=M := by ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_physical_normalized_conormal_chord_keeps_the_same_pressure_margin
#print axioms EMClassification.Tod4.actualGraph_same_tilted_room_pays_every_chord_from_two_actual_nearby_inverse_metrics_and_their_endpoint_angle_bounds
