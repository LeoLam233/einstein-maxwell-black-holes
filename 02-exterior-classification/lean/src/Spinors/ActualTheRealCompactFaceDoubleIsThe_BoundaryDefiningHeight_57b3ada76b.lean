import integration_tod3.SpinActualDoublePhysicalHeightBoundary

/-! Construct the genuine topological C30R double, not an assumed
carrier manifold. For one original nonnegative continuous boundary
height b, embed the double as |t|=b(q) in the original section times
the real line. In particular the two real sheets identify exactly
on the chosen compact physical boundary, and Hausdorff inherits
from the old section. There is no geometry copied other than the
spatial metric subsequently pasted into true signed charts. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000

abbrev ActualSpinCompactHeightDouble {S : Type*} (b : S→ℝ) :=
  {q : S×ℝ // |q.2|=b q.1}

variable {S : Type*} [TopologicalSpace S]

def actualSpinOriginalToCompactHeightDouble (b : S→ℝ) (b₀ : ∀ x,0≤b x) (x : S) :
    ActualSpinCompactHeightDouble b := ⟨(x,b x),abs_of_nonneg (b₀ x)⟩

def actualSpinSignedCompactHeightDouble (b : S→ℝ) (x : ActualSpinCompactHeightDouble b) : ℝ := x.val.2

def actualSpinProjectCompactHeightDouble (b : S→ℝ) (x : ActualSpinCompactHeightDouble b) : S := x.val.1

def actualSpinTrueCompactHeightDoubleReflection (b : S→ℝ) :
    ActualSpinCompactHeightDouble b ≃ₜ ActualSpinCompactHeightDouble b where
  toFun := fun x=>⟨(x.val.1,-x.val.2),(abs_neg _).trans x.property⟩
  invFun := fun x=>⟨(x.val.1,-x.val.2),(abs_neg _).trans x.property⟩
  left_inv := fun x=>Subtype.ext (Prod.ext rfl (neg_neg x.val.2))
  right_inv := fun x=>Subtype.ext (Prod.ext rfl (neg_neg x.val.2))
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).neg)).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).neg)).subtype_mk _

theorem actual_spin_the_genuine_compact_face_double_is_closed_and_its_two_exact_projections_are_continuous
    (b : S→ℝ) (bc : Continuous b) :
    IsClosed {q : S×ℝ | |q.2|=b q.1} ∧ Continuous (actualSpinSignedCompactHeightDouble b) ∧
      Continuous (actualSpinProjectCompactHeightDouble b) := by
  exact ⟨isClosed_eq continuous_snd.abs (bc.comp continuous_fst),continuous_snd.comp continuous_subtype_val,
    continuous_fst.comp continuous_subtype_val⟩

def actualSpinOriginalClosedHalfOfTheTrueDouble (b : S→ℝ) (bc : Continuous b) (b₀ : ∀ x,0≤b x) :
    S ≃ₜ {x : ActualSpinCompactHeightDouble b // 0≤actualSpinSignedCompactHeightDouble b x} where
  toFun := fun x=>⟨actualSpinOriginalToCompactHeightDouble b b₀ x,b₀ x⟩
  invFun := fun x=>actualSpinProjectCompactHeightDouble b x.val
  left_inv := fun _=>rfl
  right_inv := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl ?_
    have H : |x.val.val.2|=b x.val.val.1 := x.val.property
    have Z : 0≤x.val.val.2 := x.property
    exact ((abs_of_nonneg Z).symm.trans H).symm
  continuous_toFun := ((continuous_id.prodMk bc).subtype_mk _).subtype_mk _
  continuous_invFun := continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)

theorem actual_spin_the_real_reflection_swaps_open_sides_and_identifies_exactly_the_original_marked_zero_height
    (b : S→ℝ) (b₀ : ∀ x,0≤b x) (x : ActualSpinCompactHeightDouble b) :
    let s := actualSpinSignedCompactHeightDouble b
    let ρ := actualSpinTrueCompactHeightDoubleReflection b
    let q := actualSpinProjectCompactHeightDouble b
    ρ (ρ x)=x ∧ s (ρ x)= -s x ∧ q (ρ x)=q x ∧
      (ρ x=x↔s x=0) ∧
      (if 0≤s x then actualSpinOriginalToCompactHeightDouble b b₀ (q x)
        else ρ (actualSpinOriginalToCompactHeightDouble b b₀ (q x)))=x := by
  intro s ρ q
  refine ⟨Subtype.ext (Prod.ext rfl (neg_neg _)),rfl,rfl,?_,?_⟩
  · constructor
    · intro R
      have Q := congrArg s R
      change -s x=s x at Q
      linarith only [Q]
    · intro Q
      apply Subtype.ext
      refine Prod.ext rfl ?_
      change -s x=s x
      rw [Q,neg_zero]
  · by_cases h : 0≤s x
    · rw [ite_eq_left h]
      apply Subtype.ext
      refine Prod.ext rfl ?_
      exact ((abs_of_nonneg h).symm.trans x.property).symm
    · rw [ite_eq_right h]
      apply Subtype.ext
      refine Prod.ext rfl ?_
      change -(b (q x))=s x
      have A := x.property
      change |s x|=b (q x) at A
      rw [abs_of_neg (lt_of_not_ge h)] at A
      linarith only [A]

theorem actual_spin_the_original_and_reflected_embeddings_share_only_the_same_old_compact_boundary_points
    (b : S→ℝ) (b₀ : ∀ x,0≤b x) (x y : S) :
    actualSpinOriginalToCompactHeightDouble b b₀ x=
      actualSpinTrueCompactHeightDoubleReflection b (actualSpinOriginalToCompactHeightDouble b b₀ y) ↔ x=y ∧ b x=0 := by
  constructor
  · intro e
    have p : x=y := congrArg (actualSpinProjectCompactHeightDouble b) e
    have t := congrArg (actualSpinSignedCompactHeightDouble b) e
    change b x= -b y at t
    rw [←p] at t
    exact ⟨p,by linarith only [t]⟩
  · rintro ⟨rfl,zero⟩
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change b x= -b x
    rw [zero,neg_zero]

#print axioms actual_spin_the_genuine_compact_face_double_is_closed_and_its_two_exact_projections_are_continuous
#print axioms actual_spin_the_original_and_reflected_embeddings_share_only_the_same_old_compact_boundary_points
end
end EMClassification.Tod3.SpinEnd
