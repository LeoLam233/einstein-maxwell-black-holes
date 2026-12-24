import TOD4_HORIZONTAL_SHARP_INVERSE_R3
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- The true compact-core rank factors have lower bounds
all the way to s=0, separately from the positive-band outer
comparison. Only the original scalar signs Re U>0 and f<1
on this single retained block enter. -/
theorem actualGraph_same_true_core_ernst_rank_factors_have_common_bounds_including_zero
    {X : Type*} [TopologicalSpace X] (K : Set X) (Kc : IsCompact K) (hne : K.Nonempty)
    (U : X→ℂ) (f : X→ℝ) (UC : ContinuousOn U K) (fC : ContinuousOn f K)
    (U0 : ∀ x∈K,0<(U x).re) (f1 : ∀ x∈K,f x<1) :
    let ls := fun s : ℝ=>(1-s)/(1+s)
    let D := fun s : ℝ=>fun x=>‖(s:ℂ)+(1-(s:ℂ))*U x‖^2
    let q := fun s x=>sharpQ (ls s) (f x)
    ∃ d>0,∃ l>0,∃ L>0,
      ∀ s∈Icc (0:ℝ) 1,∀ x∈K,d^2≤D s x ∧ d≤q s x ∧
        l≤D s x/q s x ∧ D s x/q s x≤L := by
  intro ls D q
  have rC : ContinuousOn (fun x=>(U x).re) K := Complex.continuous_re.comp_continuousOn UC
  have mC : ContinuousOn (fun x=>1-f x) K := continuousOn_const.sub fC
  obtain ⟨r,rK,rmin⟩ := Kc.exists_isMinOn hne rC
  obtain ⟨m,mK,mmin⟩ := Kc.exists_isMinOn hne mC
  obtain ⟨b,bK,bmax⟩ := Kc.exists_isMaxOn hne fC.abs
  obtain ⟨u,uK,umax⟩ := Kc.exists_isMaxOn hne UC.norm
  let d := min 1 (min (U r).re (1-f m))
  have dp : 0<d := lt_min one_pos (lt_min (U0 r rK) (sub_pos.mpr (f1 m mK)))
  have d1 : d≤1 := min_le_left _ _
  have dr (x : X) (X : x∈K) : d≤(U x).re :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (rmin X)
  have dm (x : X) (X : x∈K) : d≤1-f x :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (mmin X)
  let l := d^2/(1+|f b|)
  let L := (1+‖U u‖)^2/d
  refine ⟨d,dp,l,by dsimp [l]; positivity,L,by dsimp [L]; positivity,?_⟩
  intro s S x X
  have s0 : 0≤s := S.1
  have s1 : s≤1 := S.2
  have ls0 : 0≤ls s := div_nonneg (sub_nonneg.mpr s1) (by positivity)
  have ls1 : ls s≤1 := div_le_one_of_le₀ (by linarith only [s0]) (by positivity)
  have ql : d≤q s x := by
    change d≤1-ls s*f x
    by_cases F : 0≤f x
    · exact (dm x X).trans (sub_le_sub_left (mul_le_of_le_one_left F ls1) _)
    · have C := mul_nonpos_of_nonneg_of_nonpos ls0 (le_of_not_ge F)
      linarith only [C,d1]
  have q0 := dp.trans_le ql
  have Q : q s x≤1+|f b| := by
    change 1-ls s*f x≤1+|f b|
    have Z : -(ls s*f x)≤|f b| := by
      calc
        _ ≤ |ls s*f x| := neg_le_abs _
        _ = ls s*|f x| := by rw [abs_mul,abs_of_nonneg ls0]
        _ ≤ |f x| := mul_le_of_le_one_left (abs_nonneg _) ls1
        _ ≤ _ := bmax X
    linarith only [Z]
  let z := (s:ℂ)+(1-(s:ℂ))*U x
  have zr : z.re=s+(1-s)*(U x).re := by simp [z,Complex.mul_re]
  have J : d≤z.re := by
    rw [zr]
    have A := mul_le_mul_of_nonneg_left d1 s0
    have B := mul_le_mul_of_nonneg_left (dr x X) (sub_nonneg.mpr s1)
    nlinarith only [A,B]
  have Dd : d^2≤D s x := pow_le_pow_left₀ dp.le
    (J.trans ((le_abs_self _).trans (Complex.abs_re_le_norm z))) _
  have Dhi : D s x≤(1+‖U u‖)^2 := by
    change ‖z‖^2≤_
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg s0,abs_of_nonneg (sub_nonneg.mpr s1)]
    have W : (1-s)*‖U x‖≤‖U u‖ :=
      (mul_le_mul_of_nonneg_left (umax X) (sub_nonneg.mpr s1)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [s0]))
    linarith only [s1,W]
  exact ⟨Dd,ql,
    (div_le_div_of_nonneg_left (sq_nonneg _) q0 Q).trans (div_le_div_of_nonneg_right Dd q0.le),
    (div_le_div_of_nonneg_right Dhi q0.le).trans (div_le_div_of_nonneg_left (sq_nonneg _) dp ql)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_same_true_core_ernst_rank_factors_have_common_bounds_including_zero
