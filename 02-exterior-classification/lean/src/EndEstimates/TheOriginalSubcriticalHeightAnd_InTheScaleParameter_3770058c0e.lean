import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace EMClassification.Tod4
open Filter Set
noncomputable section
private theorem actualPowerWordYoungStep (k:ℕ)(η:ℝ)(ηp:0<η):
 ∃A≥0,∀P:ℕ→ℝ,(∀i,0≤P i)→(∀i a,0<a→ a*P (i+1)≤2*P i+3*a^2*P (i+2))→
 P k≤A*P 0+η*P (k+1):=by
 induction k generalizing η with
 | zero =>
   refine ⟨1,zero_le_one,?_⟩
   intro P pos _;simp only [one_mul];exact le_add_of_nonneg_right (mul_nonneg ηp.le (pos _))
 | succ k ih =>
   let t:=η/6
   have tp:0<t:=div_pos ηp (by norm_num)
   obtain ⟨C,Cp,guess⟩:=ih (t/4) (div_pos tp (by norm_num))
   refine ⟨4*C/t,by positivity,?_⟩
   intro P pos row
   have prev:=guess P pos row
   have cur:=row k t tp
   change P (k+1)≤4*C/t*P 0+η*P (k+2)
   apply le_of_mul_le_mul_left _ tp
   calc
     t*P (k+1) ≤ 4*C*P 0+6*t^2*P (k+2) := by nlinarith only [prev,cur]
     _ = t*(4*C/t*P 0+η*P (k+2)) := by
       have h:η=6*t:=by dsimp only [t];ring
       rw [h];field_simp [tp.ne'] <;> ring

private theorem actualScaledEndWordEstimateFromBothEnds (j n:ℕ):
 ∃C≥0,∀P:ℕ→ℝ,(∀k,0≤P k)→(∀k a,0<a→a*P (k+1)≤2*P k+3*a^2*P (k+2))→
 P j≤C*P 0+P (j+n):=by
 induction n with
 | zero=>exact ⟨0,le_rfl,fun P _ _=>by simp⟩
 | succ n ih=>
   obtain ⟨C,Cp,prev⟩:=ih
   obtain ⟨D,Dp,last⟩:=actualPowerWordYoungStep (j+n) 1 zero_lt_one
   refine ⟨C+D,add_nonneg Cp Dp,?_⟩
   intro P pos row
   have a:=prev P pos row;have b:=last P pos row
   change P j≤(C+D)*P 0+P ((j+n)+1)
   linarith only [a,b]

/-- The scales may be any approaching family, not a smooth family. For a
fixed output word only finitely many bounded spatial derivatives are needed.
The increments are the ordinary interior line increments of the actual roof. -/
theorem c30rTod6_each_original_spatial_derivative_with_uniformly_bounded_high_jets_keeps_every_rate_strictly_below_the_actual_height_rate
 {Z:Type*}(l:Filter Z)(ε:Z→ℝ)(M:Z→ℕ→ℝ)(j:ℕ)(σ γ:ℝ)(gap:σ<γ)
 (positive:∀ᶠz in l,ε z∈Ioc (0:ℝ) 1)
 (height:∃B≥0,∀ᶠz in l,M z 0≤B*(ε z)^γ)
 (bounded:∀k:ℕ,∃B≥0,∀ᶠz in l,M z k≤B)
 (trueIncrements:∀ᶠz in l,(∀k,0≤M z k) ∧ ∀k t,0<t→ t*M z (k+1)≤2*M z k+3*t^2*M z (k+2)):
 ∃C≥0,∀ᶠz in l,M z j≤C*(ε z)^σ:=by
 let a:ℝ:=(γ-σ)/((j:ℝ)+1)
 have jp:0<(j:ℝ)+1:=by positivity
 have ap:0<a:=div_pos (sub_pos.mpr gap) jp
 have aj:a*(j:ℝ)+σ≤γ:=by
   have aj':a*((j:ℝ)+1)=γ-σ:=by dsimp only [a];field_simp
   nlinarith only [aj',ap]
 obtain ⟨n,hn⟩:=exists_nat_gt (σ/a)
 have large:σ≤a*(n:ℝ):=by have h:σ<(n:ℝ)*a:=(div_lt_iff₀ ap).mp hn;linarith only [h]
 obtain ⟨C₀,Cp,step⟩:=actualScaledEndWordEstimateFromBothEnds j n
 obtain ⟨B₀,bp,bound0⟩:=height
 obtain ⟨B₁,ep,bound1⟩:=bounded (j+n)
 refine ⟨C₀*B₀+B₁,by positivity,?_⟩
 filter_upwards [positive,bound0,bound1,trueIncrements] with z hz h₀ h₁ row
 let r:=ε z
 let t:=r^a
 have rp:0<r:=hz.1
 have tp:0<t:=Real.rpow_pos_of_pos rp _
 have powt(m:ℕ):t^m=r^(a*(m:ℝ)):=by
   dsimp only [t];rw [←Real.rpow_natCast,←Real.rpow_mul rp.le]
 have small:r^γ ≤ t^j*r^σ:=by
   rw [powt,←Real.rpow_add rp]
   exact Real.rpow_le_rpow_of_exponent_ge rp hz.2 aj
 have tail:t^n≤r^σ:=by
   rw [powt];exact Real.rpow_le_rpow_of_exponent_ge rp hz.2 large
 let P:=fun k:ℕ=>M z k*t^k
 have inc(k:ℕ)(b:ℝ)(hp:0<b):b*P (k+1)≤2*P k+3*b^2*P (k+2):=by
   have paidRow:=row.2 k (b*t) (mul_pos hp tp)
   have paid:=mul_le_mul_of_nonneg_right paidRow (pow_nonneg tp.le k)
   dsimp only [P];simp only [pow_succ]; nlinarith only [paid]
 have result:=step P (fun k=>mul_nonneg (row.1 k) (pow_nonneg tp.le k)) inc
 have hj:0<t^j:=pow_pos tp _
 apply le_of_mul_le_mul_right _ hj
 calc
   M z j*t^j ≤ C₀*M z 0+ M z (j+n)*t^(j+n) := by simpa only [P,pow_zero,mul_one] using result
   _ ≤ C₀*(B₀*r^γ)+B₁*(t^j*t^n) := by
      rw [←pow_add];exact add_le_add (mul_le_mul_of_nonneg_left h₀ Cp) (mul_le_mul_of_nonneg_right h₁ (pow_nonneg tp.le _))
   _ ≤ C₀*(B₀*(t^j*r^σ))+B₁*(t^j*r^σ) := by gcongr
   _ = (C₀*B₀+B₁)*(ε z)^σ*t^j := by dsimp only [r];ring
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_each_original_spatial_derivative_with_uniformly_bounded_high_jets_keeps_every_rate_strictly_below_the_actual_height_rate
