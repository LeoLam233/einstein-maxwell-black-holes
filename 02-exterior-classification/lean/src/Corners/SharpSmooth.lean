import C30RSeat03AFMatrix
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Basic

open Set Filter Function Metric Matrix
open scoped Topology Matrix BigOperators ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- Uniform C¹ control over a *fixed positive* parameter interval, with no
assumption about a moving subsequence. The nonlinear factors are bounded, and
their differences from the true limiting coefficients are linear in the size
of the original rest-field error. -/
theorem c30r_compact_sharp_parameter_flat_perturbation
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ℝ)
    (O : Set (ℝ×E)) (oo : IsOpen O)
    (base : ∀ s∈Icc a (1:ℝ),(s,(0:E))∈O)
    (f : ℝ×E→F) (smooth : ContDiffOn ℝ 1 f O) :
    ∃ η>0, ∃ K≥0, ∀ s∈Icc a 1, ∀ x : E, ‖x‖≤η →
      (s,x)∈O ∧ ‖f (s,x)‖≤K ∧ ‖f (s,x)-f (s,0)‖≤K*‖x‖ := by
  let i := fun s : ℝ=>(s,(0:E))
  let h := Icc a (1:ℝ)
  have hc : IsCompact h := isCompact_Icc
  have ic : Continuous i := continuous_id.prodMk continuous_const
  have inc : i '' h ⊆ O := by rintro _ ⟨s,hs,rfl⟩; exact base s hs
  obtain ⟨η,η0,room⟩ := (hc.image ic).exists_cthickening_subset_open oo inc
  let K := h ×ˢ closedBall (0:E) η
  have fin : IsCompact K := hc.prod (isCompact_closedBall _ _)
  have OK : K ⊆ O := by
    rintro ⟨s,x⟩ ⟨hs,hx⟩
    have d : dist (s,x) (i s)≤η := by
      rw [Prod.dist_eq,dist_self,dist_zero_right,max_le_iff]
      exact ⟨η0.le, mem_closedBall_zero_iff.mp hx⟩
    exact room (mem_cthickening_of_dist_le (s,x) (i s) η (i '' h) ⟨s,hs,rfl⟩ d)
  have dcont : ContinuousOn (fderiv ℝ f) O := smooth.continuousOn_fderiv_of_isOpen oo (by norm_num)
  obtain ⟨b,bf⟩ := fin.exists_bound_of_continuousOn (smooth.continuousOn.mono OK)
  obtain ⟨l,ld⟩ := fin.exists_bound_of_continuousOn (dcont.mono OK)
  let L := max 0 (max b l)
  have lL : l≤L := (le_max_right b l).trans (le_max_right _ _)
  have bL : b≤L := (le_max_left b l).trans (le_max_right _ _)
  refine ⟨η,η0,L,le_max_left _ _,?_⟩
  intro s hs x hx
  have X : (s,x)∈K := ⟨hs, mem_closedBall_zero_iff.mpr hx⟩
  have Z : (s,(0:E))∈K := ⟨hs,mem_closedBall_self η0.le⟩
  have ck : Convex ℝ K := convex_Icc _ _ |>.prod (convex_closedBall _ _)
  have df : ∀ q∈K,DifferentiableAt ℝ f q := fun q hq=>
    ((smooth q (OK hq)).contDiffAt (oo.mem_nhds (OK hq))).differentiableAt (by norm_num)
  have price := Convex.norm_image_sub_le_of_norm_fderiv_le df (fun q hq=>(ld q hq).trans lL) ck Z X
  have eq : ‖(s,x)-(s,(0:E))‖=‖x‖ := by simp [Prod.norm_def]
  exact ⟨OK X,(bf _ X).trans bL,by simpa only [eq] using price⟩

abbrev C30RAFRankState := ℝ × (ℝ × ℂ)

/-- `Q=(1+s)q₀` and `D=|s+(1-s)U|²`, using the true covariant `g_tt+1`. -/
def c30rAFSharpQ (v : C30RAFRankState) : ℝ := 2*v.1+(1-v.1)*v.2.1
def c30rAFSharpD (v : C30RAFRankState) : ℝ :=
  (v.1+(1-v.1)*v.2.2.re)^2+((1-v.1)*v.2.2.im)^2

/-- A/A∞ = (D/s²)^(1/3) (Q/(2s))^(2/3), in logarithmic form on its actual
positive chamber. This is an algebraic frame normalization, not an expansion. -/
def c30rAFSharpA (v : C30RAFRankState) : ℝ :=
  Real.exp ((Real.log (c30rAFSharpD v / v.1^2) + 2*Real.log (c30rAFSharpQ v/(2*v.1)))/3)

def c30rAFSharpFactors (v : C30RAFRankState) : Fin 4 → ℝ :=
  let A := c30rAFSharpA v
  let Q := c30rAFSharpQ v
  ![ A,
     A*(2*v.1/Q)^2,
     A*(2*v.1)*(1+v.1)/Q^2,
     A*(1-v.1)*(1+3*v.1+(1-v.1)*v.2.1)/Q^2 ]

theorem c30r_real_rank_one_factors_have_uniform_bound_and_base_price
    (δ : ℝ) (d0 : 0<δ) :
    ∃ η>0, ∃ K≥0, ∀ s∈Icc δ 1, ∀ x : ℝ × ℂ, ‖x‖≤η →
      0<c30rAFSharpQ (s,x) ∧ 0<c30rAFSharpD (s,x) ∧
      (∀ j : Fin 4, |c30rAFSharpFactors (s,x) j|≤K) ∧
      |c30rAFSharpFactors (s,x) 0-1|≤K*‖x‖ ∧ |c30rAFSharpFactors (s,x) 1-1|≤K*‖x‖ := by
  let O := {v : C30RAFRankState | 0<v.1 ∧ 0<c30rAFSharpQ v ∧ 0<c30rAFSharpD v}
  have qC : ContDiff ℝ 1 c30rAFSharpQ := by unfold c30rAFSharpQ; fun_prop
  have zC : ContDiff ℝ 1 (fun v : C30RAFRankState=>v.2.2) := contDiff_snd.comp contDiff_snd
  have reC : ContDiff ℝ 1 (fun v : C30RAFRankState=>v.2.2.re) := Complex.reCLM.contDiff.comp zC
  have imC : ContDiff ℝ 1 (fun v : C30RAFRankState=>v.2.2.im) := Complex.imCLM.contDiff.comp zC
  have dC : ContDiff ℝ 1 c30rAFSharpD := by unfold c30rAFSharpD; fun_prop
  have oo : IsOpen O := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const qC.continuous).inter (isOpen_lt continuous_const dC.continuous))
  have b (s : ℝ) (hs : s∈Icc δ 1) : (s,(0:ℝ × ℂ))∈O := by
    have h := d0.trans_le hs.1
    simp [O,c30rAFSharpQ,c30rAFSharpD,h,show (0:ℝ)<2*s by positivity, sq_pos_of_pos h]
  have sF : ContDiffOn ℝ 1 (fun v : C30RAFRankState=>v.1) O := contDiff_fst.contDiffOn
  have qF := qC.contDiffOn (s:=O)
  have dF := dC.contDiffOn (s:=O)
  have nd (v : C30RAFRankState) (h : v∈O) : v.1^2≠0 := pow_ne_zero _ h.1.ne'
  have ns (v : C30RAFRankState) (h : v∈O) : 2*v.1≠0 := mul_ne_zero (by norm_num) h.1.ne'
  have nq (v : C30RAFRankState) (h : v∈O) : c30rAFSharpQ v≠0 := h.2.1.ne'
  have da := dF.div (sF.pow 2) nd
  have qa := qF.div (contDiffOn_const.mul sF) ns
  have logd := da.log (fun v h=>(div_pos h.2.2 (sq_pos_of_pos h.1)).ne')
  have logq := qa.log (fun v h=>(div_pos h.2.1 (mul_pos (by norm_num) h.1)).ne')
  have aF : ContDiffOn ℝ 1 c30rAFSharpA O := ((logd.add (contDiffOn_const.mul logq)).div_const 3).exp
  have F : ContDiffOn ℝ 1 c30rAFSharpFactors O := by
    apply contDiffOn_pi.mpr
    intro j
    fin_cases j
    · exact aF
    · exact aF.mul (((contDiffOn_const.mul sF).div qF nq).pow 2)
    · exact ((aF.mul (contDiffOn_const.mul sF)).mul (contDiffOn_const.add sF)).div (qF.pow 2)
        (fun v h=>pow_ne_zero 2 (nq v h))
    · have dtt : ContDiffOn ℝ 1 (fun v : C30RAFRankState=>v.2.1) O :=
        (contDiff_fst.comp contDiff_snd).contDiffOn
      exact (((aF.mul (contDiffOn_const.sub sF)).mul
        ((contDiffOn_const.add (contDiffOn_const.mul sF)).add ((contDiffOn_const.sub sF).mul dtt)))).div
        (qF.pow 2) (fun v h=>pow_ne_zero 2 (nq v h))
  obtain ⟨η,ep,K,hK,price⟩ := c30r_compact_sharp_parameter_flat_perturbation δ O oo b c30rAFSharpFactors F
  refine ⟨η,ep,K,hK,?_⟩
  intro s hs x hx
  obtain ⟨hv,B,L⟩ := price s hs x hx
  have sp := d0.trans_le hs.1
  have q0 : c30rAFSharpQ (s,(0:ℝ × ℂ))=2*s := by simp [c30rAFSharpQ]
  have d0 : c30rAFSharpD (s,(0:ℝ × ℂ))=s^2 := by simp [c30rAFSharpD]
  have a0 : c30rAFSharpA (s,(0:ℝ × ℂ))=1 := by
    simp [c30rAFSharpA,q0,d0,sp.ne']
  have base (j : Fin 4) (hj : j=0 ∨ j=1) : c30rAFSharpFactors (s,(0:ℝ × ℂ)) j=1 := by
    rcases hj with rfl|rfl <;> simp [c30rAFSharpFactors,a0,q0,sp.ne']
  have slots (j : Fin 4) : |c30rAFSharpFactors (s,x) j|≤K :=
    ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (c30rAFSharpFactors (s,x)) j)).trans B
  have dif (j : Fin 4) (hj : j=0∨j=1) : |c30rAFSharpFactors (s,x) j-1|≤K*‖x‖ := by
    rw [←base j hj,←Real.norm_eq_abs]
    exact (norm_le_pi_norm (c30rAFSharpFactors (s,x)-c30rAFSharpFactors (s,(0:ℝ × ℂ))) j).trans L
  exact ⟨hv.2.1,hv.2.2,slots,dif 0 (Or.inl rfl),dif 1 (Or.inr rfl)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_real_rank_one_factors_have_uniform_bound_and_base_price
