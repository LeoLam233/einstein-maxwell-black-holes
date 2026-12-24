import TOD2_NORM_LIFT_IVP_R2

/-! Clip only the ODE trial curves (not the spacetime fields).
The physically constructed solution never uses the clip:
the integrated radial envelope is strictly below the admitted strip. -/
namespace EMClassification.RadialLiftIVP
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option maxRecDepth 3200
set_option maxHeartbeats 2900000

def clip (h y : ℝ) : ℝ := max (-h) (min h y)

theorem clip_in_strip (h y : ℝ) (hh : 0≤h) : |clip h y|≤h :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clip_is_id_on_strip (h y : ℝ) (hy : |y|≤h) : clip h y=y := by
  obtain ⟨H₁,H₂⟩ := abs_le.mp hy
  rw [clip,min_eq_right H₂,max_eq_right H₁]

theorem clip_real_nonexpansive (h a b : ℝ) : ‖clip h a-clip h b‖≤‖a-b‖ := by
  simp only [Real.norm_eq_abs,clip,max_def,min_def]
  split_ifs <;> simp only [abs_le] <;> constructor <;>
    first | linarith only [le_abs_self (a-b),neg_le_abs (a-b)] |
      linarith [le_abs_self (a-b),neg_le_abs (a-b)]

def rightSideInStrip (F : Time×ℝ→ℝ) (h : C(Time,ℝ))
    (nonneg : ∀t,0≤h t)
    (cont : ContinuousOn F {u| |u.2|≤h u.1}) : C(Time×ℝ,ℝ) where
  toFun u := F (u.1,clip (h u.1) u.2)
  continuous_toFun := by
    have L : Continuous (fun u:Time×ℝ=>(u.1,clip (h u.1) u.2)) := by
      apply continuous_fst.prodMk
      exact ((h.continuous.comp continuous_fst).neg).max
        ((h.continuous.comp continuous_fst).min continuous_snd)
    apply continuousOn_univ.mp
    exact cont.comp L.continuousOn
      (fun u _=>clip_in_strip (h u.1) u.2 (nonneg u.1))

theorem solve_actual_ODE_in_moving_strip
    (F : Time×ℝ→ℝ) (h L M : C(Time,ℝ))
    (h0 : ∀t,0≤h t) (hL : ∀t,0≤L t) (cF : ContinuousOn F {u| |u.2|≤h u.1})
    (small : (∫s in (0:ℝ)..1,L (ParallelIVP.clamp s))≤1/2)
    (price : ∀t:Time,∀a b:ℝ,|a|≤h t→|b|≤h t→‖F (t,a)-F (t,b)‖≤L t*‖a-b‖)
    (amplitude : ∀t:Time,∀a:ℝ,|a|≤h t→‖F (t,a)‖≤M t)
    (improve : ∀t:Time,(∫s in 0..t.val,M (ParallelIVP.clamp s))<h t) :
    ∃ y : ℝ→ℝ,y 0=0 ∧ ∀t:Time,
      HasDerivAt y (F (t,y t.val)) t.val ∧
        ‖y t.val‖≤(∫s in 0..t.val,M (ParallelIVP.clamp s)) ∧ |y t.val|<h t := by
  let f := rightSideInStrip F h h0 cF
  have P (t : Time) (a b : ℝ) : ‖f (t,a)-f (t,b)‖≤L t*‖a-b‖ := by
    change ‖F (t,clip (h t) a)-F (t,clip (h t) b)‖≤L t*‖a-b‖
    exact (price t _ _ (clip_in_strip _ _ (h0 t)) (clip_in_strip _ _ (h0 t))).trans
      (mul_le_mul_of_nonneg_left (clip_real_nonexpansive (h t) a b) (hL t))
  have A (t : Time) (a : ℝ) : ‖f (t,a)‖≤M t :=
    amplitude t _ (clip_in_strip _ _ (h0 t))
  obtain ⟨y,z,Y⟩ := solve_integrated_vertical_ODE f L M hL small P A
  refine ⟨y,z,?_⟩
  intro t
  have W : |y t.val|<h t := by rw [←Real.norm_eq_abs]; exact (Y t).2.trans_lt (improve t)
  have Q : f (t,y t.val)=F (t,y t.val) := by
    change F (t,clip (h t) (y t.val))=F (t,y t.val)
    rw [clip_is_id_on_strip _ _ W.le]
  exact ⟨Q ▸ (Y t).1,(Y t).2,W⟩

end
end EMClassification.RadialLiftIVP
#print axioms EMClassification.RadialLiftIVP.clip_real_nonexpansive
#print axioms EMClassification.RadialLiftIVP.solve_actual_ODE_in_moving_strip
