import TOD4_TOD5_S1_ACTUAL_THE_ACTUAL_FIRST_TEMPORAL_PRODUCT_RETAINS_ITS_REPARAMETRIZED_PHYSICAL_JET_AND_INVERSE_R2
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Filter Function Topology
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

set_option maxHeartbeats 2100000 in
/-- The true physical temporal product has a whole smooth
inverse room for comparing its transversals, not merely
one inverse derivative at the original named center. The
uniformly invertible smaller interval is obtained by
continuity of the actual first derivative. -/
theorem actualS1_true_native_product_has_one_smaller_wholly_smooth_inverse_room_and_full_jet_throughout
    (f : OpenPartialHomeomorph E F) (q : E) (Q : q∈f.source)
    (D : ContDiffOn ℝ ∞ f f.source) (L : E≃L[ℝ] F)
    (Df : HasFDerivAt f L.toContinuousLinearMap q)
    (df : Module.finrank ℝ E=Module.finrank ℝ F) :
    ∃ U : Set E,IsOpen U∧q∈U∧U⊆f.source∧
      ContDiffOn ℝ ∞ f.symm (f '' U) ∧
      ∀ x∈U,∃ A : E≃L[ℝ] F,HasFDerivAt f A.toContinuousLinearMap x := by
  let d := fderiv ℝ f
  let K := L.symm.toContinuousLinearMap
  let T := L.toContinuousLinearMap
  let δ := 1/(‖K‖+1)
  have K₀ : 0<‖K‖+1 := by positivity
  have δ₀ : 0<δ := one_div_pos.mpr K₀
  have qd : d q=T := Df.fderiv
  have diff : ContinuousOn d f.source := (D.fderiv_of_isOpen f.open_source (m:=0) (by norm_num)).continuousOn
  have h : ContinuousAt (fun x=>‖d x-T‖) q :=
    ((diff.continuousAt (f.open_source.mem_nhds Q)).sub continuousAt_const).norm
  have closeD : ∀ᶠ x in 𝓝 q,‖d x-T‖<δ := by
    have H : ∀ᶠ z in 𝓝 (‖d q-T‖),z<δ := by
      rw [qd,sub_self,norm_zero]
      exact Iio_mem_nhds δ₀
    exact h.tendsto.eventually H
  obtain ⟨U,A,Uo,qU⟩ := mem_nhds_iff.mp ((f.open_source.eventually_mem Q).and closeD)
  have US : U⊆f.source := fun _ x=>(A x).1
  have J (x : E) (X : x∈U) : ∃ A : E≃L[ℝ] F,HasFDerivAt f A.toContinuousLinearMap x := by
    let B := d x
    have b0 : ‖T-B‖<δ := by rw [norm_sub_rev]; exact (A X).2
    have factor : ‖K‖*‖T-B‖<1 := calc
      ‖K‖*‖T-B‖ ≤ (‖K‖+1)*‖T-B‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < (‖K‖+1)*δ := mul_lt_mul_of_pos_left b0 K₀
      _ = 1 := by dsimp [δ]; field_simp
    have nb (u : E) (B0 : B u=0) : u=0 := by
      by_contra ne
      have w : (T-B) u=T u := by
        change T u-B u=T u
        rw [B0,sub_zero]
      have h₀ : ‖u‖=‖K (T u)‖ := congrArg norm (L.symm_apply_apply u).symm
      have less : ‖u‖<‖u‖ := calc
        ‖u‖ = ‖K (T u)‖ := h₀
        _ ≤ ‖K‖*‖T u‖ := K.le_opNorm _
        _ = ‖K‖*‖(T-B) u‖ := by rw [w]
        _ ≤ ‖K‖*(‖T-B‖*‖u‖) := mul_le_mul_of_nonneg_left ((T-B).le_opNorm u) (norm_nonneg _)
        _ = (‖K‖*‖T-B‖)*‖u‖ := by rw [mul_assoc]
        _ < ‖u‖ := by simpa only [one_mul] using mul_lt_mul_of_pos_right factor (norm_pos_iff.mpr ne)
      exact (lt_irrefl _ less)
    have inj : Injective B := by
      intro x y H
      have V : B (x-y)=0 := by rw [map_sub,H,sub_self]
      exact sub_eq_zero.mp (nb _ V)
    have sur : Surjective B :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=B.toLinearMap) df).mp inj
    let L' : E≃L[ℝ] F := (LinearEquiv.ofBijective B.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
    refine ⟨L',?_⟩
    exact ((D.contDiffAt (f.open_source.mem_nhds (US X))).differentiableAt (by simp)).hasFDerivAt
  refine ⟨U,Uo,qU,US,?_,J⟩
  rintro _ ⟨x,X,rfl⟩
  obtain ⟨B,BD⟩ := J x X
  have X' := US X
  have inv : f.symm (f x)=x := f.left_inv X'
  have BD' : HasFDerivAt f B.toContinuousLinearMap (f.symm (f x)) := inv.symm ▸ BD
  have F' : ContDiffAt ℝ ∞ f (f.symm (f x)) :=
    inv.symm ▸ D.contDiffAt (f.open_source.mem_nhds X')
  exact (f.contDiffAt_symm (f.map_source X') BD' F').contDiffWithinAt

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_native_product_has_one_smaller_wholly_smooth_inverse_room_and_full_jet_throughout

