import integration_tod3.StationaryRicciConnectionGerm
import integration_tod3.StationaryPrimitiveChart

/-! A pair of actual null axes determines the whole normal plane
of its common positive screen. This uses the genuine two defining
covectors of the same selected chamber, no choice of an unrelated
orthonormal tetrad. Thus zero mixed slots verified on either
physical generator imply zero on every normal used by g_b. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function StationaryPrimitive StationaryRicci
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9500000

theorem actual_spin_the_original_nonzero_null_axis_and_its_positive_common_screen_force_the_true_cross_pairing_nonzero
    (B : ChartBilinear) (S : Submodule ℝ SpaceTimeModel) (l k : SpaceTimeModel)
    (sym : ∀ a b,B a b=B b a) (l₀ : l≠0) (ll : B l l=0)
    (screen : ∀ v,v∈S↔B l v=0 ∧ B k v=0) (pos : ∀ v∈S,v≠0→0<B v v) :
    B l k≠0 := by
  intro b
  have h : l∈S := (screen l).2 ⟨ll,(sym k l).trans b⟩
  exact (pos l h l₀).ne' ll

theorem actual_spin_the_same_two_true_null_axes_span_every_normal_to_their_one_positive_spacetime_screen
    (B : ChartBilinear) (S : Submodule ℝ SpaceTimeModel) (l k : SpaceTimeModel)
    (sym : ∀ a b,B a b=B b a) (ll : B l l=0) (kk : B k k=0) (lk : B l k≠0)
    (screen : ∀ v,v∈S↔B l v=0 ∧ B k v=0)
    (pos : ∀ v∈S,v≠0→0<B v v) (n : SpaceTimeModel) (normal : ∀ w∈S,B n w=0) :
    n=(B k n/B l k) • l+(B l n/B l k) • k := by
  let a := B k n/B l k
  let b := B l n/B l k
  let w := n-(a • l+b • k)
  have pa : a*B l k=B k n := div_mul_cancel₀ _ lk
  have pb : b*B l k=B l n := div_mul_cancel₀ _ lk
  have vl : B l w=0 := by
    change B l (n-(a • l+b • k))=0
    simp only [map_sub,map_add,map_smul,smul_eq_mul,ll,mul_zero,zero_add,pb,sub_self]
  have vk : B k w=0 := by
    change B k (n-(a • l+b • k))=0
    simp only [map_sub,map_add,map_smul,smul_eq_mul,kk,mul_zero,add_zero,sym k l,pa,sub_self]
  have wS : w∈S := (screen w).2 ⟨vl,vk⟩
  have zero : B w w=0 := by
    change B (n-(a • l+b • k)) w=0
    simp only [map_sub,map_add,map_smul,_root_.sub_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
      normal w wS,vl,vk,mul_zero,add_zero,sub_self]
  have wz : w=0 := by
    by_contra h
    exact (pos w wS h).ne' zero
  exact sub_eq_zero.mp wz

theorem actual_spin_the_genuine_maxwell_or_corrected_Komar_mixed_zero_on_both_true_null_axes_pays_every_normal_of_that_exact_screen
    (B : ChartBilinear) (S : Submodule ℝ SpaceTimeModel) (l k : SpaceTimeModel)
    (sym : ∀ a b,B a b=B b a) (ll : B l l=0) (kk : B k k=0) (lk : B l k≠0)
    (screen : ∀ v,v∈S↔B l v=0 ∧ B k v=0) (pos : ∀ v∈S,v≠0→0<B v v)
    (F : ChartBilinear) (fl : ∀ v∈S,F l v=0) (fk : ∀ v∈S,F k v=0) :
    ∀ n v,(∀ w∈S,B n w=0)→v∈S→F n v=0 := by
  intro n v hn hv
  have R := actual_spin_the_same_two_true_null_axes_span_every_normal_to_their_one_positive_spacetime_screen B S l k sym ll kk lk screen pos n hn
  rw [R]
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,fl v hv,fk v hv,mul_zero,add_zero]

#print axioms actual_spin_the_same_two_true_null_axes_span_every_normal_to_their_one_positive_spacetime_screen
#print axioms actual_spin_the_genuine_maxwell_or_corrected_Komar_mixed_zero_on_both_true_null_axes_pays_every_normal_of_that_exact_screen
end
end EMClassification.Tod3.SpinEnd
