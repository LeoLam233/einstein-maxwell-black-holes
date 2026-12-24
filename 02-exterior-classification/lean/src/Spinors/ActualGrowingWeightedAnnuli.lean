import integration_tod3.SpinActualTailAnnulusPrice
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Original growing-test source price on the actual cylinder
annuli. No finite total end volume is assumed; their uniformly
bounded volumes and the exponential Dirac rate suffice. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section

theorem actual_tail_annular_summable_budget
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X→ℝ) (fm : AEStronglyMeasurable f μ) (fn : ∀ x,0≤f x)
    (K : ℕ→Set X) (Km : ∀ n,MeasurableSet (K n)) (Ku : (⋃ n,K n)=univ)
    (b m : ℕ→ℝ) (bp : ∀ n,0≤b n)
    (M : ∀ n,μ (K n)≤ENNReal.ofReal (m n))
    (B : ∀ n x,x∈K n→f x≤b n) (sum : Summable (fun n=>b n*m n)) :
    Integrable f μ := by
  let G (n : ℕ) := (K n).indicator (fun _ : X=>ENNReal.ofReal (b n))
  have Gm (n : ℕ) : Measurable (G n) := measurable_const.indicator (Km n)
  have pointwise (x : X) : ENNReal.ofReal (f x)≤∑' n,G n x := by
    obtain ⟨n,hn⟩ := mem_iUnion.mp (show x∈⋃ n,K n by rw [Ku]; exact mem_univ x)
    calc
      ENNReal.ofReal (f x)≤ ENNReal.ofReal (b n) := ENNReal.ofReal_le_ofReal (B n x hn)
      _=G n x := (indicator_of_mem hn (fun _ : X=>ENNReal.ofReal (b n))).symm
      _≤∑' n,G n x := ENNReal.le_tsum (f:=fun n=>G n x) n
  have L (n : ℕ) : (∫⁻ x,G n x ∂μ)≤ENNReal.ofReal (b n*m n) := by
    unfold G
    rw [lintegral_indicator (Km n),lintegral_const,Measure.restrict_apply_univ,ENNReal.ofReal_mul (bp n)]
    gcongr
    exact M n
  refine ⟨fm,?_⟩
  change (∫⁻ x,‖f x‖ₑ ∂μ)<∞
  rw [lintegral_congr (fun x=>by rw [←ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (fn x)])]
  calc
    _≤∫⁻ x,∑' n,G n x ∂μ := lintegral_mono pointwise
    _=∑' n,∫⁻ x,G n x ∂μ := lintegral_tsum (fun n=>(Gm n).aemeasurable)
    _≤∑' n,ENNReal.ofReal (b n*m n) := ENNReal.tsum_le_tsum L
    _<∞ := sum.tsum_ofReal_lt_top

theorem actual_growing_exponential_shell_series :
    Summable (fun n : ℕ=>((n:ℝ)+2)^2*Real.exp (-2*(n:ℝ))) := by
  have S₂ := Real.summable_pow_mul_exp_neg_nat_mul 2 (r:=2) (by norm_num)
  have S₁ := Real.summable_pow_mul_exp_neg_nat_mul 1 (r:=2) (by norm_num)
  have S₀ := Real.summable_pow_mul_exp_neg_nat_mul 0 (r:=2) (by norm_num)
  refine ((S₂.add (S₁.mul_left 4)).add (S₀.mul_left 4)).congr ?_
  intro n
  ring

theorem actual_growing_weighted_Dirac_source_annuli
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (s d ω : X→ℝ) (sm : Measurable s) (dm : AEStronglyMeasurable d μ)
    (C Vol : ℝ) (C₀ : 0≤C) (w : ∀ x,ω x=((1+s x)^2)⁻¹)
    (s₀ : ∀ x,0≤s x) (d₀ : ∀ x,0≤d x) (d1 : ∀ x,d x≤C*Real.exp (-s x))
    (volume : ∀ n : ℕ,μ (s ⁻¹' Ico (n:ℝ) ((n:ℝ)+1))≤ENNReal.ofReal Vol) :
    Integrable (fun x=>(ω x)⁻¹*(d x)^2) μ := by
  let K (n : ℕ) := s ⁻¹' Ico (n:ℝ) ((n:ℝ)+1)
  let b (n : ℕ) := C^2*((n:ℝ)+2)^2*Real.exp (-2*(n:ℝ))
  have Km (n : ℕ) : MeasurableSet (K n) := sm measurableSet_Ico
  have Ku : (⋃ n,K n)=univ := by
    apply eq_univ_of_forall
    intro x
    refine mem_iUnion.mpr ⟨⌊s x⌋₊,?_⟩
    exact ⟨Nat.floor_le (s₀ x),Nat.lt_floor_add_one (s x)⟩
  have f : AEStronglyMeasurable (fun x=>(ω x)⁻¹*(d x)^2) μ := by
    simp only [w,inv_inv]
    exact ((measurable_const.add sm).aestronglyMeasurable.pow 2).mul (dm.pow 2)
  have fn : ∀ x,0≤(ω x)⁻¹*(d x)^2 := by intro x; rw [w,inv_inv]; positivity
  have est (n : ℕ) (x : X) (hx : x∈K n) : (ω x)⁻¹*(d x)^2≤b n := by
    have N : (n:ℝ)≤s x ∧ s x<(n:ℝ)+1 := hx
    have W : (1+s x)^2≤((n:ℝ)+2)^2 :=
      pow_le_pow_left₀ (by linarith only [s₀ x]) (by linarith only [N.2]) 2
    have R : Real.exp (-s x)≤Real.exp (-(n:ℝ)) := Real.exp_le_exp.mpr (neg_le_neg N.1)
    have H : (d x)^2≤(C*Real.exp (-(n:ℝ)))^2 :=
      pow_le_pow_left₀ (d₀ x) ((d1 x).trans (mul_le_mul_of_nonneg_left R C₀)) 2
    rw [w,inv_inv]
    refine (mul_le_mul W H (sq_nonneg _) (sq_nonneg _)).trans ?_
    have E : (Real.exp (-(n:ℝ)))^2=Real.exp (-2*(n:ℝ)) := by rw [←Real.exp_nat_mul]; congr 1; ring
    rw [mul_pow,E]
    unfold b
    apply le_of_eq
    ring
  apply actual_tail_annular_summable_budget μ _ f fn K Km Ku b (fun _=>Vol) (fun _=>by positivity) volume est
  have H := (actual_growing_exponential_shell_series.mul_left (C^2)).mul_right Vol
  convert H using 1
  funext n
  unfold b
  ring

#print axioms actual_tail_annular_summable_budget
#print axioms actual_growing_weighted_Dirac_source_annuli
end
end EMClassification.Tod3.SpinEnd
