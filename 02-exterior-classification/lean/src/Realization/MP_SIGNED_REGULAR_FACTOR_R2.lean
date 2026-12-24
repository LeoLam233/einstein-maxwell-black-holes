import MODEL_FOUNDATION_R3
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! C30R L5580–87, on the actual finite collection of MP
centres. Rationalize rather than divide an unknown germ by
r: every other centre then produces an explicit signed,
nonsingular candidate h₁ at r=0. -/
namespace EMClassification
open Set Filter Function
open scoped BigOperators
noncomputable section
set_option maxRecDepth 4050
set_option maxHeartbeats 1850000

theorem norm_mp_spatial_dot_self_pos (x : Spatial) (hx : x≠0) :
    0<spatialDot x x := by
  by_contra! h
  apply hx
  funext i
  have B : (x i)^2≤spatialDot x x := by
    unfold spatialDot
    rw [pow_two]
    exact Finset.single_le_sum (fun j (_:j∈Finset.univ)=>mul_self_nonneg (x j)) (Finset.mem_univ i)
  have : x i=0 := by nlinarith only [B,h]
  exact this

theorem norm_mp_radial_spatial_square (d n : Spatial) (r : ℝ) :
    spatialDot (d+r • n) (d+r • n)-spatialDot d d=
      r*(2*spatialDot d n+r*spatialDot n n) := by
  simp [spatialDot,Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem norm_mp_regular_scalar_rationalized
    (m r S A B : ℝ) (a : 0<A) (b : 0<B) (eq : A^2-B^2=r*S) :
    m/A=m/B+r*(-m*S/(A*B*(A+B))) := by
  have q : (A-B)*(A+B)=r*S := by nlinarith only [eq]
  field_simp [a.ne',b.ne',(add_pos a b).ne']
  linear_combination -m*q

namespace MPCenters
variable {k : ℕ}

def actualMPBlowupPosition (P : MPCenters k) (i : Fin k) (r : ℝ) (n : Spatial) : Spatial :=
  P.center i+r • n

def actualMPRegularCenterRadius (P : MPCenters k) (i j : Fin k) (r : ℝ) (n : Spatial) : ℝ :=
  let z := P.actualMPBlowupPosition i r n-P.center j
  Real.sqrt (spatialDot z z)

def actualMPRegularBaseRadius (P : MPCenters k) (i j : Fin k) : ℝ :=
  let z := P.center i-P.center j
  Real.sqrt (spatialDot z z)

def actualMPRegularBase (P : MPCenters k) (i : Fin k) : ℝ :=
  1+∑j:Fin k,if j=i then 0 else P.mass j/P.actualMPRegularBaseRadius i j

def actualMPRegularSignedFactor (P : MPCenters k) (i : Fin k) (r : ℝ) (n : Spatial) : ℝ :=
  ∑j:Fin k,if j=i then 0 else
    let A := P.actualMPRegularCenterRadius i j r n
    let B := P.actualMPRegularBaseRadius i j
    let d := P.center i-P.center j
    (-P.mass j*(2*spatialDot d n+r*spatialDot n n)/(A*B*(A+B)))

theorem actualMPRegularBaseRadius_pos
    (P : MPCenters k) (i j : Fin k) (hij : i≠j) :
    0<P.actualMPRegularBaseRadius i j :=
  Real.sqrt_pos.2 (norm_mp_spatial_dot_self_pos _ (sub_ne_zero.mpr (fun h=>hij (P.distinct h))))

theorem actualMPRegularSignedShape
    (P : MPCenters k) (i j : Fin k) (hij : i≠j) (r : ℝ) (n : Spatial)
    (sep : P.actualMPBlowupPosition i r n≠P.center j) :
    let A := P.actualMPRegularCenterRadius i j r n
    let B := P.actualMPRegularBaseRadius i j
    let d := P.center i-P.center j
    P.mass j/A=P.mass j/B+r*(-P.mass j*(2*spatialDot d n+r*spatialDot n n)/(A*B*(A+B))) := by
  intro A B d
  have a : 0<A := Real.sqrt_pos.2 (norm_mp_spatial_dot_self_pos _ (sub_ne_zero.mpr sep))
  have b : 0<B := P.actualMPRegularBaseRadius_pos i j hij
  have eq : P.actualMPBlowupPosition i r n-P.center j=d+r • n := by
    unfold actualMPBlowupPosition d
    abel
  have g : d≠0 := sub_ne_zero.mpr (fun h=>hij (P.distinct h))
  have A₂ : A^2=spatialDot (d+r • n) (d+r • n) := by
    show (Real.sqrt (spatialDot (P.actualMPBlowupPosition i r n-P.center j)
      (P.actualMPBlowupPosition i r n-P.center j)))^2=_
    rw [eq,Real.sq_sqrt]
    have J : d+r • n≠0 := by rw [←eq];exact sub_ne_zero.mpr sep
    exact (norm_mp_spatial_dot_self_pos _ J).le
  have B₂ : B^2=spatialDot d d := Real.sq_sqrt (norm_mp_spatial_dot_self_pos _ g).le
  have price := norm_mp_radial_spatial_square d n r
  rw [←A₂,←B₂] at price
  exact norm_mp_regular_scalar_rationalized (P.mass j) r _ A B a b price

theorem actualMP_harmonic_factor_exact_blowup
    (P : MPCenters k) (i : Fin k) (r : ℝ) (n : Spatial) (hr : 0<r)
    (u : spatialDot n n=1)
    (sep : ∀j,P.actualMPBlowupPosition i r n≠P.center j) :
    P.H ⟨P.actualMPBlowupPosition i r n,sep⟩=
      P.mass i/r+P.actualMPRegularBase i+r*P.actualMPRegularSignedFactor i r n := by
  let x := P.actualMPBlowupPosition i r n
  have x₀ : x-P.center i=r • n := by unfold x actualMPBlowupPosition;abel
  have R₀ : P.actualMPRegularCenterRadius i i r n=r := by
    change Real.sqrt (spatialDot (x-P.center i) (x-P.center i))=r
    rw [x₀]
    have W : spatialDot (r • n) (r • n)=r^2*spatialDot n n := by
      simp [spatialDot,Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul]
      ring
    rw [W,u,mul_one,Real.sqrt_sq hr.le]
  let C := fun j:Fin k=>if j=i then P.mass i/r else 0
  let B := fun j:Fin k=>if j=i then 0 else P.mass j/P.actualMPRegularBaseRadius i j
  let D := fun j:Fin k=>if j=i then 0 else
    let A := P.actualMPRegularCenterRadius i j r n
    let B := P.actualMPRegularBaseRadius i j
    let d := P.center i-P.center j
    (-P.mass j*(2*spatialDot d n+r*spatialDot n n)/(A*B*(A+B)))
  have M (j : Fin k) : P.mass j/P.actualMPRegularCenterRadius i j r n=C j+B j+r*D j := by
    by_cases q : j=i
    · subst j
      simp [R₀,C,B,D]
    · simp only [C,B,D,q,ite_false,zero_add]
      exact P.actualMPRegularSignedShape i j (Ne.symm q) r n (sep j)
  have sumC : ∑j,C j=P.mass i/r := by simp [C]
  unfold H actualMPRegularBase actualMPRegularSignedFactor
  change 1+(∑j,P.mass j/P.actualMPRegularCenterRadius i j r n)=P.mass i/r+(1+∑j,B j)+r*∑j,D j
  simp_rw [M]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sumC,←Finset.mul_sum]
  ring

end MPCenters
end
end EMClassification
#print axioms EMClassification.MPCenters.actualMPRegularSignedShape
#print axioms EMClassification.MPCenters.actualMP_harmonic_factor_exact_blowup

