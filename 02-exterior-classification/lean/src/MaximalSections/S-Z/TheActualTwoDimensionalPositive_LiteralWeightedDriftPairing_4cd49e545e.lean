import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace EMClassification.Tod4
open Set MeasureTheory
open scoped BigOperators ContDiff
noncomputable section
set_option autoImplicit false

/-- The physical dual angular metric uses its own two-component first
derivative. Its Hilbert columns are chosen in the actual angular chart. -/
def c30rTod5ActualScreenEnergyPair (a b c:ℝ) (v:ℝ×ℝ):ℝ×ℝ :=
  (Real.sqrt a*v.1+(b/Real.sqrt a)*v.2,Real.sqrt (c-b^2/a)*v.2)

def c30rTod5ActualScreenDualPair (a b c:ℝ) (v z:ℝ×ℝ):ℝ :=
  a*v.1*z.1 + b*(v.1*z.2+v.2*z.1)+c*v.2*z.2

theorem c30rTod5_positive_actual_screen_quadratic_pays_both_native_positive_pivots
    (a b c:ℝ) (pos:∀v:ℝ×ℝ,v≠0→0<c30rTod5ActualScreenDualPair a b c v v) :
    0<a∧0<c-b^2/a := by
  have ap:0<a:=by
    have q:=pos (1,0) (by intro eq;have h:=congrArg Prod.fst eq;norm_num at h)
    simpa [c30rTod5ActualScreenDualPair] using q
  have p:=pos (-(b/a),1) (by intro eq;have h:=congrArg Prod.snd eq;norm_num at h)
  have e:c30rTod5ActualScreenDualPair a b c (-(b/a),1) (-(b/a),1)=c-b^2/a:=by
    dsimp [c30rTod5ActualScreenDualPair]
    field_simp [ap.ne']
    <;> ring
  exact ⟨ap,e ▸ p⟩

theorem c30rTod5_the_two_actual_normalized_angular_columns_give_the_literal_original_dual_metric_pairing
    (a b c:ℝ) (ap:0<a) (cp:0≤c-b^2/a) (v z:ℝ×ℝ) :
    let f:=c30rTod5ActualScreenEnergyPair a b c
    (f v).1*(f z).1+(f v).2*(f z).2=c30rTod5ActualScreenDualPair a b c v z := by
  intro f
  let s:=Real.sqrt a
  let t:=Real.sqrt (c-b^2/a)
  have sn:s≠0:=(Real.sqrt_pos.2 ap).ne'
  have s2:s^2=a:=Real.sq_sqrt ap.le
  have t2:t^2=c-b^2/a:=Real.sq_sqrt cp
  have q:(b/s)^2=b^2/a:=by rw [div_pow,s2]
  have st:s*(b/s)=b:=by field_simp [sn]
  change (s*v.1+(b/s)*v.2)*(s*z.1+(b/s)*z.2)+(t*v.2)*(t*z.2)=_
  calc
    _=s^2*v.1*z.1+s*(b/s)*(v.1*z.2+v.2*z.1)+((b/s)^2+t^2)*v.2*z.2:=by ring
    _=_:=by rw [s2,st,q,t2]; dsimp [c30rTod5ActualScreenDualPair]; ring

theorem c30rTod5_the_original_measured_screen_energy_pair_has_smooth_coefficients_in_its_own_two_angular_columns
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (O:Set E)(a b c:E→ℝ)(sa:ContDiffOn ℝ ∞ a O)(sb:ContDiffOn ℝ ∞ b O)(sc:ContDiffOn ℝ ∞ c O)
    (pa:∀y∈O,0<a y)(pc:∀y∈O,0<c y-(b y)^2/(a y))
    (v:E→ℝ×ℝ)(vs:ContDiffOn ℝ ∞ v O):
    ContDiffOn ℝ ∞ (fun y=>c30rTod5ActualScreenEnergyPair (a y) (b y) (c y) (v y)) O := by
  have s:ContDiffOn ℝ ∞ (fun y=>Real.sqrt (a y)) O:=sa.sqrt (fun y h=>(pa y h).ne')
  have h:ContDiffOn ℝ ∞ (fun y=>c y-(b y)^2/(a y)) O:=
    sc.sub ((sb.pow 2).div sa (fun y hy=>(pa y hy).ne'))
  have s₂:ContDiffOn ℝ ∞ (fun y=>Real.sqrt (c y-(b y)^2/(a y))) O:=
    h.sqrt (fun y hy=>(pc y hy).ne')
  have sb':ContDiffOn ℝ ∞ (fun y=>b y/Real.sqrt (a y)) O:=
    sb.div s (fun y hy=>(Real.sqrt_pos.2 (pa y hy)).ne')
  have v₁:ContDiffOn ℝ ∞ (fun y=> (v y).1) O:=
    (contDiff_fst.contDiffOn : ContDiffOn ℝ ∞ (fun z:ℝ×ℝ=>z.1) univ).comp vs (fun _ _=>mem_univ _)
  have v₂:ContDiffOn ℝ ∞ (fun y=> (v y).2) O:=
    (contDiff_snd.contDiffOn : ContDiffOn ℝ ∞ (fun z:ℝ×ℝ=>z.2) univ).comp vs (fun _ _=>mem_univ _)
  exact ((s.mul v₁).add (sb'.mul v₂)).prodMk (s₂.mul v₂)

/-- The nonnegative partition weight is divided by neither the physical
rho nor the true clock. Its square root makes the two L² pairings add
to the geometric measure-weighted gradient and drift energy in the
same chart, including where this partition function is zero. -/
theorem c30rTod5_same_partition_weight_on_trial_and_test_columns_gives_exact_physical_weak_energy
    {X:Type*}[MeasurableSpace X](μ:Measure X)
    (a b c density χ:X→ℝ)(du drift dtest:X→ℝ×ℝ)
    (piv:∀ᵐ y ∂μ,0<a y∧0≤c y-(b y)^2/a y)
    (weight:∀ᵐ y ∂μ,0≤χ y*density y):
    let F:=fun y v=>Real.sqrt (χ y*density y) • c30rTod5ActualScreenEnergyPair (a y) (b y) (c y) v
    (∀ᵐ y ∂μ,
      ((F y (du y)).1+(F y (drift y)).1)*(F y (dtest y)).1+
        ((F y (du y)).2+(F y (drift y)).2)*(F y (dtest y)).2=
      χ y*density y*(c30rTod5ActualScreenDualPair (a y) (b y) (c y) (du y) (dtest y)+
                      c30rTod5ActualScreenDualPair (a y) (b y) (c y) (drift y) (dtest y))) ∧
    (∫y,((F y (du y)).1+(F y (drift y)).1)*(F y (dtest y)).1+
        ((F y (du y)).2+(F y (drift y)).2)*(F y (dtest y)).2 ∂μ)=
    (∫y,χ y*density y*(c30rTod5ActualScreenDualPair (a y) (b y) (c y) (du y) (dtest y)+
                       c30rTod5ActualScreenDualPair (a y) (b y) (c y) (drift y) (dtest y)) ∂μ) := by
  intro F
  have eq : ∀ᵐ y ∂μ,
      ((F y (du y)).1+(F y (drift y)).1)*(F y (dtest y)).1+
        ((F y (du y)).2+(F y (drift y)).2)*(F y (dtest y)).2=
      χ y*density y*(c30rTod5ActualScreenDualPair (a y) (b y) (c y) (du y) (dtest y)+
                      c30rTod5ActualScreenDualPair (a y) (b y) (c y) (drift y) (dtest y)) := by
    filter_upwards [piv,weight] with y p w
    let K:=c30rTod5ActualScreenEnergyPair (a y) (b y) (c y)
    let s:=Real.sqrt (χ y*density y)
    have eq:s^2=χ y*density y:=Real.sq_sqrt w
    have t₁:=c30rTod5_the_two_actual_normalized_angular_columns_give_the_literal_original_dual_metric_pairing
      (a y) (b y) (c y) p.1 p.2 (du y) (dtest y)
    have t₂:=c30rTod5_the_two_actual_normalized_angular_columns_give_the_literal_original_dual_metric_pairing
      (a y) (b y) (c y) p.1 p.2 (drift y) (dtest y)
    change (s*(K (du y)).1+s*(K (drift y)).1)*(s*(K (dtest y)).1)+
       (s*(K (du y)).2+s*(K (drift y)).2)*(s*(K (dtest y)).2)=_
    calc
      _=s^2*(((K (du y)).1*(K (dtest y)).1+(K (du y)).2*(K (dtest y)).2)+
             ((K (drift y)).1*(K (dtest y)).1+(K (drift y)).2*(K (dtest y)).2)):=by ring
      _=_:=by rw [eq,t₁,t₂]
  exact ⟨eq,integral_congr_ae eq⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_positive_actual_screen_quadratic_pays_both_native_positive_pivots
#print axioms EMClassification.Tod4.c30rTod5_the_two_actual_normalized_angular_columns_give_the_literal_original_dual_metric_pairing
#print axioms EMClassification.Tod4.c30rTod5_the_original_measured_screen_energy_pair_has_smooth_coefficients_in_its_own_two_angular_columns
#print axioms EMClassification.Tod4.c30rTod5_same_partition_weight_on_trial_and_test_columns_gives_exact_physical_weak_energy
