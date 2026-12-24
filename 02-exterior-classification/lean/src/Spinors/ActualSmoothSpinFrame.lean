import integration_tod3.SpinActualPositiveOrthonormalFrame
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The original h yields smooth coframe and dual frame locally.
Their inverse relationship is verified exactly; the Clifford Gram
in the written Dirac is the original inverse metric. -/
namespace EMClassification.Tod3.SpinClifford
open Set SpinCompactness
open scoped ContDiff BigOperators
noncomputable section

def actualSpinFrame (g : SpinRealMatrix) : SpinRealMatrix :=
  !![(cholP g)⁻¹,-cholQ g/(cholP g*cholS g),
      (cholQ g*cholU g-cholR g*cholS g)/(cholP g*cholS g*cholW g);
      0,(cholS g)⁻¹,-cholU g/(cholS g*cholW g);
      0,0,(cholW g)⁻¹]

theorem actual_spin_coframe_dual_exact (g : SpinRealMatrix)
    (sym : ∀ i j,g i j=g j i)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic g v) :
    actualSpinCoframe g * actualSpinFrame g=1 ∧
      actualSpinFrame g * actualSpinCoframe g=1 := by
  obtain ⟨p,s,w,_⟩ := actual_spin_cholesky_coefficients g sym pos
  have p₀ : cholP g≠0 := (Real.sqrt_pos.2 p).ne'
  have s₀ : cholS g≠0 := (Real.sqrt_pos.2 s).ne'
  have w₀ : cholW g≠0 := (Real.sqrt_pos.2 w).ne'
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [actualSpinFrame,actualSpinCoframe,Matrix.mul_apply,Fin.sum_univ_succ,
      p₀,s₀,w₀] <;>
    field_simp [p₀,s₀,w₀] <;> ring

theorem actual_spin_dual_frame_reads_metric (g : SpinRealMatrix)
    (sym : ∀ i j,g i j=g j i)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic g v) :
    g*(actualSpinFrame g * (actualSpinFrame g).transpose)=1 ∧
      (actualSpinFrame g).transpose*g*actualSpinFrame g=1 := by
  obtain ⟨met,_⟩ := actual_spin_coframe_gram_positive g sym pos
  obtain ⟨i,_⟩ := actual_spin_coframe_dual_exact g sym pos
  have j : (actualSpinFrame g).transpose*(actualSpinCoframe g).transpose=1 := by
    have k := congrArg Matrix.transpose i
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using k
  have j' : (actualSpinCoframe g).transpose*(actualSpinFrame g).transpose=1 := by
    obtain ⟨_,e⟩ := actual_spin_coframe_dual_exact g sym pos
    have k := congrArg Matrix.transpose e
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using k
  let P := actualSpinCoframe g
  let F := actualSpinFrame g
  change g*(F*F.transpose)=1 ∧ F.transpose*g*F=1
  constructor
  · calc
      g*(F*F.transpose) = (P.transpose*P)*(F*F.transpose) :=
        congrArg (fun M : SpinRealMatrix=>M*(F*F.transpose)) met.symm
      _ = P.transpose*((P*F)*F.transpose) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [show P*F=1 from i,Matrix.one_mul,j']
  · calc
      (F.transpose*g)*F=(F.transpose*(P.transpose*P))*F :=
        congrArg (fun M : SpinRealMatrix=>(F.transpose*M)*F) met.symm
      _ = ((F.transpose*P.transpose)*P)*F := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [show F.transpose*P.transpose=1 from j,Matrix.one_mul,i]

theorem actual_spin_frame_smooth_on (Ω : Set CubePoint) (g : CubePoint→SpinRealMatrix)
    (h : ∀ i j,ContDiffOn ℝ ∞ (fun x=>g x i j) Ω)
    (sym : ∀ x∈Ω,∀ i j,g x i j=g x j i)
    (pos : ∀ x∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (g x) v) :
    (∀ i j,ContDiffOn ℝ ∞ (fun x=>actualSpinCoframe (g x) i j) Ω) ∧
      (∀ i j,ContDiffOn ℝ ∞ (fun x=>actualSpinFrame (g x) i j) Ω) := by
  have Q (x : CubePoint) (hx : x∈Ω) := actual_spin_cholesky_coefficients (g x) (sym x hx) (pos x hx)
  have p (x : CubePoint) (hx : x∈Ω) : cholP (g x)≠0 := (Real.sqrt_pos.2 (Q x hx).1).ne'
  have s (x : CubePoint) (hx : x∈Ω) : cholS (g x)≠0 := (Real.sqrt_pos.2 (Q x hx).2.1).ne'
  have w (x : CubePoint) (hx : x∈Ω) : cholW (g x)≠0 := (Real.sqrt_pos.2 (Q x hx).2.2.1).ne'
  have P : ContDiffOn ℝ ∞ (fun x=>cholP (g x)) Ω := (h 0 0).sqrt fun x hx=>(Q x hx).1.ne'
  have R : ContDiffOn ℝ ∞ (fun x=>cholR (g x)) Ω := (h 0 2).div P p
  have B : ContDiffOn ℝ ∞ (fun x=>cholQ (g x)) Ω := (h 0 1).div P p
  have S : ContDiffOn ℝ ∞ (fun x=>cholS (g x)) Ω :=
    ((h 1 1).sub (B.pow 2)).sqrt fun x hx=>(Q x hx).2.1.ne'
  have U : ContDiffOn ℝ ∞ (fun x=>cholU (g x)) Ω := ((h 1 2).sub (B.mul R)).div S s
  have W : ContDiffOn ℝ ∞ (fun x=>cholW (g x)) Ω :=
    (((h 2 2).sub (R.pow 2)).sub (U.pow 2)).sqrt fun x hx=>(Q x hx).2.2.1.ne'
  have ps (x : CubePoint) (hx : x∈Ω) : cholP (g x)*cholS (g x)≠0 :=
    mul_ne_zero (p x hx) (s x hx)
  have sw (x : CubePoint) (hx : x∈Ω) : cholS (g x)*cholW (g x)≠0 :=
    mul_ne_zero (s x hx) (w x hx)
  have psw (x : CubePoint) (hx : x∈Ω) : cholP (g x)*cholS (g x)*cholW (g x)≠0 :=
    mul_ne_zero (ps x hx) (w x hx)
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact P | exact B | exact R | exact S | exact U | exact W | exact contDiffOn_const
  · intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact P.inv p | exact B.neg.div (P.mul S) ps |
      exact ((B.mul U).sub (R.mul S)).div ((P.mul S).mul W) psw |
      exact S.inv s | exact U.neg.div (S.mul W) sw | exact W.inv w | exact contDiffOn_const

def actualSpinCliffordGram (g : CubePoint→SpinRealMatrix) (x : CubePoint) : SpinRealMatrix :=
  fun i j=>writtenSpinInverseGram (fun i y j=>actualSpinFrame (g y) i j) i j x

theorem actual_spin_Clifford_Gram_inverse (g : CubePoint→SpinRealMatrix) (x : CubePoint)
    (sym : ∀ i j,g x i j=g x j i)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (g x) v) :
    g x * actualSpinCliffordGram g x=1 := by
  have E : actualSpinCliffordGram g x=
      actualSpinFrame (g x)*(actualSpinFrame (g x)).transpose := by
    ext i j
    simp [actualSpinCliffordGram,writtenSpinInverseGram,dot,Matrix.mul_apply,Fin.sum_univ_succ]
    ring
  rw [E]
  exact (actual_spin_dual_frame_reads_metric (g x) sym pos).1

#print axioms actual_spin_coframe_dual_exact
#print axioms actual_spin_dual_frame_reads_metric
#print axioms actual_spin_frame_smooth_on
#print axioms actual_spin_Clifford_Gram_inverse
end
end EMClassification.Tod3.SpinClifford
