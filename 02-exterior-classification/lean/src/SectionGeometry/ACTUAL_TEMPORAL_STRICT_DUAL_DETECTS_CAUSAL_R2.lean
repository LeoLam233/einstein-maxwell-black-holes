import TOD6_HORIZON_ACTUAL_AUXILIARY_OBSERVER_FORM_R3
import Mathlib.Analysis.Real.Sqrt

/-! Strictly timelike covectors detect the original closed
physical cone. The explicit orthogonal decomposition serves as
an actual finite-dimensional separation theorem for the
limit of widened normalized arcs. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

theorem actualS1_spacelike_vector_is_detected_by_actual_future_timelike_covector
    (B : ChartBilinear) (S : ∀ u v,B u v=B v u)
    (V v : SpaceTimeModel) (T : B V V<0) (Q : 0<B v v)
    (F : B v V≤0) :
    ∃ w : SpaceTimeModel,B w w<0 ∧ B w V<0 ∧ 0<B v w := by
  let k := -B V V
  let m := -B v V
  let z := v-(m/k) • V
  have k0 : 0<k := neg_pos.mpr T
  have m0 : 0≤m := neg_nonneg.mpr F
  have VV : B V V= -k := by simp [k]
  have vV : B v V= -m := by simp [m]
  have Vv : B V v= -m := (S _ _).trans vV
  have R : (m/k)*k=m := div_mul_cancel₀ _ k0.ne'
  have zV : B z V=0 := by
    simp only [z,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,vV,VV,mul_neg,R,sub_self]
  have Vz : B V z=0 := (S _ _).trans zV
  have zz : B z z=B v v+m^2/k := by
    simp only [z,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,vV,Vv,VV]
    field_simp [k0.ne']
    ring
  have vz : B v z=B z z := by
    calc
      B v z = B v v-(m/k)*B v V := by simp only [z,map_sub,map_smul,smul_eq_mul]
      _ = B z z := by rw [zz,vV]; ring
  let s := B z z
  have s0 : 0<s := by rw [show s=B z z from rfl,zz]; positivity
  have D : m^2<k*s := by
    rw [show s=B z z from rfl,zz,mul_add,show k*(m^2/k)=m^2 by
      rw [mul_comm]; exact div_mul_cancel₀ _ k0.ne']
    exact lt_add_of_pos_left _ (mul_pos k0 Q)
  let lo := m/s
  let hi := Real.sqrt (k/s)
  have lo0 : 0≤lo := div_nonneg m0 s0.le
  have lh : lo<hi := by
    have H : lo^2 < k/s := by
      apply (lt_div_iff₀ s0).mpr
      dsimp [lo]
      have BB : (m/s)^2*s=m^2/s := by field_simp [s0.ne']
      rw [BB]
      exact (div_lt_iff₀ s0).mpr D
    rw [←Real.sq_sqrt (div_nonneg k0.le s0.le)] at H
    by_contra! H'
    exact H.not_ge (pow_le_pow_left₀ (Real.sqrt_nonneg _) H' 2)
  let a := (lo+hi)/2
  have la : lo<a := by dsimp [a]; linarith only [lh]
  have ah : a<hi := by dsimp [a]; linarith only [lh]
  have a0 : 0≤a := lo0.trans la.le
  have aSq : a^2<k/s :=
    (pow_lt_pow_left₀ ah a0 (by decide : (2:ℕ)≠0)).trans_eq
      (Real.sq_sqrt (div_nonneg k0.le s0.le))
  have kS := (lt_div_iff₀ s0).mp aSq
  have mS := (div_lt_iff₀ s0).mp la
  let w := V+a • z
  refine ⟨w,?_,?_,?_⟩
  · change B (V+a • z) (V+a • z)<0
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,VV,Vz,zV,mul_zero,zero_add,add_zero]
    change -k+a*(a*s)<0
    linarith only [kS,show a*(a*s)=a^2*s by ring]
  · change B (V+a • z) V<0
    simpa only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,zV,mul_zero,add_zero] using T
  · change 0<B v (V+a • z)
    simp only [map_add,map_smul,smul_eq_mul,vV,vz]
    change 0< -m+a*s
    linarith only [mS]

theorem actualS1_original_closed_future_cone_reads_every_strict_dual
    {G : Cov2} {O : Set SpaceTimeModel} {V : SpaceTimeModel→SpaceTimeModel}
    (L : ChartCone G O V) (x : SpaceTimeModel) (X : x∈O) (v : SpaceTimeModel)
    (v0 : v≠0)
    (all : ∀ w,ChartTimelike G V x w→chartB G x v w≤0) :
    ChartCausal G V x v := by
  have T := L.time x X
  have F := all (V x) ⟨T,T⟩
  have Q : chartB G x v v≤0 := by
    by_contra! P
    obtain ⟨w,Z,W,N⟩ := actualS1_spacelike_vector_is_detected_by_actual_future_timelike_covector
      (chartB G x) (L.metric x X).2.2 (V x) v T P F
    exact N.not_ge (all w ⟨Z,W⟩)
  exact ⟨Q,lt_of_le_of_ne F (L.pair_ne_zero X v0 Q T)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_spacelike_vector_is_detected_by_actual_future_timelike_covector
#print axioms EMClassification.Tod4.actualS1_original_closed_future_cone_reads_every_strict_dual