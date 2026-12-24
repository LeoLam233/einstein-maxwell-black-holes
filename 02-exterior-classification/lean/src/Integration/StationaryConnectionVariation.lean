import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! C30R L3096–3109. Covariant derivative and trace of the actual
metric variation y⊗ζ+ζ⊗y. No unit normalization of the Killing slot. -/
namespace EMClassification.Tod3.StationaryRicci
open scoped BigOperators
abbrev I := Fin 4
abbrev Cov := I→ℝ
abbrev Cov₂ := I→I→ℝ
noncomputable section
def raise (G : Cov₂) (v : Cov) : Cov := fun i => ∑ a,G i a*v a
def halfsym (Z : Cov₂) : Cov₂ := fun b c => (Z b c+Z c b)/2
def exd (Z : Cov₂) : Cov₂ := fun b c => Z b c-Z c b
def mixedMetricJet (y ζ : Cov) (Y Z : Cov₂) : I→Cov₂ :=
  fun b c i => Y b c*ζ i+y c*Z b i+Z b c*y i+ζ c*Y b i
def mixedLowerConnection (y ζ : Cov) (Y Z : Cov₂) (i b c : I) : ℝ :=
  (mixedMetricJet y ζ Y Z b c i+mixedMetricJet y ζ Y Z c b i-
    mixedMetricJet y ζ Y Z i b c)/2
def mixedCovConnection (y ζ : Cov) (Y Z : Cov₂) (i b c : I) : ℝ :=
  y i*halfsym Z b c+Y b i*ζ c+Y c i*ζ b+
    (y c*exd Z b i+y b*exd Z c i)/2
def mixedConnection (G : Cov₂) (y ζ : Cov) (Y Z : Cov₂) (i b c : I) : ℝ :=
  raise G (fun a => mixedCovConnection y ζ Y Z a b c) i

theorem actual_mixed_lower_connection
    (y ζ : Cov) (Y Z : Cov₂) (hK : ∀ i j,Y i j= -Y j i) (i b c : I) :
    mixedLowerConnection y ζ Y Z i b c=mixedCovConnection y ζ Y Z i b c := by
  unfold mixedLowerConnection mixedCovConnection mixedMetricJet halfsym exd
  linear_combination (ζ i/2)*(hK b c) - (ζ b/2)*(hK c i) - (ζ c/2)*(hK b i)

theorem actual_mixed_connection
    (G : Cov₂) (y ζ : Cov) (Y Z : Cov₂) (hK : ∀ i j,Y i j= -Y j i)
    (i b c : I) :
    raise G (fun a => mixedLowerConnection y ζ Y Z a b c) i =
      mixedConnection G y ζ Y Z i b c := by
  unfold mixedConnection raise
  simp only [actual_mixed_lower_connection y ζ Y Z hK]

theorem symmetric_skew_trace_zero (G Y : Cov₂)
    (hG : ∀ i j,G i j=G j i) (hY : ∀ i j,Y i j= -Y j i) :
    (∑ i,∑ a,G i a*Y i a)=0 := by
  let r : ℝ := ∑ i,∑ a,G i a*Y i a
  have hr : r= -r := calc
    _ = ∑ a,∑ i,G i a*Y i a := Finset.sum_comm
    _ = ∑ a,∑ i,-(G a i*Y a i) := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro i _
      rw [hG i a,hY i a,mul_neg]
    _ = -r := by simp only [Finset.sum_neg_distrib,r]
  linarith

theorem tod_sum_div (f : I→ℝ) (c : ℝ) :
    (∑ i, f i/c) = (∑ i,f i)/c := by
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem actual_mixed_connection_trace (G : Cov₂) (y ζ : Cov) (Y Z : Cov₂) (c : I)
    (hG : ∀ i j,G i j=G j i) (hK : ∀ i j,Y i j= -Y j i) :
    (∑ i,mixedConnection G y ζ Y Z i i c) =
      ∑ i, ((raise G y i)*Z c i+(raise G (Y c) i)*ζ i) := by
  have hB : ∀ i j,exd Z i j= -(exd Z j i) := by
    intros; unfold exd; ring
  have hYsum : (∑ i,raise G (Y i) i)=0 := symmetric_skew_trace_zero G Y hG hK
  have hBsum : (∑ i,raise G (exd Z i) i)=0 := symmetric_skew_trace_zero G (exd Z) hG hB
  have hEach (i : I) : mixedConnection G y ζ Y Z i i c =
      (raise G y i)*halfsym Z i c+(raise G (Y i) i)*ζ c+
      (raise G (Y c) i)*ζ i+((raise G (exd Z i) i)*y c+
          (∑ a,G i a*y i*exd Z c a))/2 := by
    unfold mixedConnection mixedCovConnection raise
    calc
      _ = ∑ a, (G i a*y a*halfsym Z i c+G i a*Y i a*ζ c+G i a*Y c a*ζ i+
        (G i a*exd Z i a*y c+G i a*y i*exd Z c a)/2) := by
        apply Finset.sum_congr rfl; intro a _; ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,tod_sum_div,Finset.sum_mul]
  have hrev : (∑ i,∑ a,G i a*y i*exd Z c a) =
          ∑ a,(raise G y a)*exd Z c a := calc
    _ = ∑ a,∑ i,G i a*y i*exd Z c a := Finset.sum_comm
    _ = _ := by
      unfold raise
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro i _
      rw [hG i a]
  have hadd : (∑ i,raise G y i*halfsym Z i c)+
      (∑ i,raise G y i*exd Z c i)/2 = ∑ i,raise G y i*Z c i := by
    rw [←tod_sum_div,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    unfold halfsym exd; ring
  simp only [hEach,Finset.sum_add_distrib,tod_sum_div,←Finset.sum_mul,hYsum,hBsum,
    zero_mul,add_zero,zero_add,hrev]
  linear_combination hadd

#print axioms actual_mixed_lower_connection
#print axioms actual_mixed_connection
#print axioms symmetric_skew_trace_zero
#print axioms actual_mixed_connection_trace
end
end EMClassification.Tod3.StationaryRicci

