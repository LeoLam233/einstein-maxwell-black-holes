import TOD4_TOD5_S1_ACTUAL_THE_GENUINE_NATIVE_INWARD_AVERAGE_KEEPS_THE_MOVED_STRICT_CONORMAL_IN_THE_SAME_PHYSICAL_METRIC_R8
import TOD4_TOD5_S1_ACTUAL_THE_BUFFERED_FLAT_CORNER_SCREEN_CHOOSES_ITS_OWN_NORMALIZED_INWARD_KERNEL_R4

namespace EMClassification.Tod4
open Set Filter Function Topology Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 6300000 in
/-- One actual moved weak height and its genuine buffered inward
direction produce arbitrarily accurate smooth approximants, with
a strict conormal margin measured at their own graph points in
the same physical metric. The mollifier samples only the original
open side, including when the graph test point is at the natural
boundary. This local result leaves the artificial rim to the
larger true weak graph and the original annulus cutoff. -/
theorem actualS1_the_same_moved_weak_height_produces_one_genuine_smooth_inward_average_with_its_original_strict_cone_margin
    (V K O : Set SpaceModel) (Vo : IsOpen V) (KV : K⊆closure V) (VO : V⊆O)
    (u : SpaceModel→ℝ) (d : SpaceModel) (ε₀ M ρ α : ℝ)
    (εp : 0<ε₀) (M₀ : 0≤M) (ρ₀ : 0<ρ) (α₀ : 0<α)
    {L : NNReal} (uL : LipschitzOnWith L u (closure V))
    (uB : ∀ x∈closure V,|u x|≤M)
    (fit : ∀ ε∈Ioo (0:ℝ) ε₀,∀ x∈K,∀ y : SpaceModel,‖y‖≤ε→x+ε•d-y∈V)
    (Q : Set (ℝ×SpaceModel))
    (g : (ℝ×SpaceModel)→(ℝ×SpaceModel)→L[ℝ](ℝ×SpaceModel)→L[ℝ]ℝ)
    {C : NNReal} (gL : LipschitzOnWith C g Q)
    (m η ν : ℝ) (m₀ : 0<m) (η₀ : 0<η) (ν₀ : 0≤ν) (pay : (C:ℝ)≤2*ν*η)
    (buffer : ∀ x∈K,∀ t : ℝ,|t-u x|≤ρ→(t,x)∈Q)
    (cross : ∀ q∈Q,∀ v : ℝ×SpaceModel,‖v‖=1→g q v v≤0→g q v (1,0)≤0→g q v (1,0)≤ -2*η)
    (old : ∀ᵐ y ∂(volume : Measure SpaceModel).restrict V,
      let e : ℝ×SpaceModel := (1,0)
      let q := (u y,y)
      q∈Q ∧ g q e e≤0 ∧ (∀ v,g q e v=g q v e)∧
      ∀ v : ℝ×SpaceModel,g q v v≤0→g q v e<0→m*‖v‖≤v.1-fderiv ℝ u y v.2) :
    ∃ (ε : ℝ) (φ : ContDiffBump (0 : SpaceModel)) (U : SpaceModel→ℝ),
      ε∈Ioo (0:ℝ) ε₀∧φ.rOut=ε∧EqOn U u (closure V)∧
      let w := actualS1NativeShiftAverage U (φ.normed (volume : Measure SpaceModel)) (ε•d)
      ContDiff ℝ ∞ w∧
      ∀ x∈K, x∈closure O ∧ |w x-u x|<α∧(w x,x)∈Q∧
        ∀ v : ℝ×SpaceModel,‖v‖=1→g (w x,x) v v≤0→g (w x,x) v (1,0)≤0→
          m/4≤v.1-fderiv ℝ w x v.2 := by
  let B := ‖d‖+1
  let J := (1+2*(L:ℝ))*B
  let P := 1+(L:ℝ)*B+(C:ℝ)*J+ν*J
  let R := min ε₀ (min α (min ρ (min η (min (1/2:ℝ) (m/4)))))
  have BP : 0<B := by dsimp [B]; positivity
  have JP : 0<J := by dsimp [J]; positivity
  have Pp : 0<P := by dsimp [P]; positivity
  have R₀ : 0<R := by dsimp [R]; positivity
  let ε := R/(2*P)
  have ε₁ : 0<ε := by dsimp [ε]; positivity
  have eq : ε*P=R/2 := by dsimp only [ε]; field_simp [Pp.ne']
  have hL : 0≤(L:ℝ)*B := mul_nonneg L.property BP.le
  have hC : 0≤(C:ℝ)*J := mul_nonneg C.property JP.le
  have hN : 0≤ν*J := mul_nonneg ν₀ JP.le
  have Pl : 1≤P :=
    (le_add_of_nonneg_right hL).trans ((le_add_of_nonneg_right hC).trans (le_add_of_nonneg_right hN))
  have eR : ε≤R/2 := by
    have L := mul_le_mul_of_nonneg_left Pl ε₁.le
    rwa [mul_one,eq] at L
  have er : ε<R := eR.trans_lt (half_lt_self R₀)
  have Ez : ε∈Ioo (0:ℝ) ε₀ := ⟨ε₁,er.trans_le (min_le_left _ _)⟩
  have take (x : ℝ) (X : x≤P) : ε*x≤R/2 :=
    (mul_le_mul_of_nonneg_left X ε₁.le).trans_eq eq
  have lB : (L:ℝ)*B≤P :=
    (le_add_of_nonneg_left zero_le_one).trans ((le_add_of_nonneg_right hC).trans (le_add_of_nonneg_right hN))
  have cB : (C:ℝ)*J≤P :=
    (le_add_of_nonneg_left (add_nonneg zero_le_one hL)).trans (le_add_of_nonneg_right hN)
  have nB : ν*J≤P := le_add_of_nonneg_left (add_nonneg (add_nonneg zero_le_one hL) hC)
  have rr : R≤α∧R≤ρ∧R≤η∧R≤1/2∧R≤m/4 := by
    exact ⟨(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))⟩
  let φ : ContDiffBump (0 : SpaceModel) := ⟨ε/2,ε,half_pos ε₁,half_lt_self ε₁⟩
  let κ := φ.normed (volume : Measure SpaceModel)
  have supp (y : SpaceModel) (Y : ε<‖y‖) : κ y=0 := by
    apply notMem_support.mp
    rw [show support κ=ball 0 φ.rOut from φ.support_normed_eq]
    intro Q
    have K := mem_ball.mp Q
    rw [dist_zero_right] at K
    exact (not_lt_of_ge Y.le) K
  have κD : ContDiff ℝ ∞ κ := φ.contDiff_normed
  have κC : HasCompactSupport κ := φ.hasCompactSupport_normed
  have κ₀ : ∀ y,0≤κ y := φ.nonneg_normed (μ:=volume)
  have mass : (∫ y : SpaceModel,κ y)=1 := φ.integral_normed
  have κI : Integrable κ (volume : Measure SpaceModel) := κD.continuous.integrable_of_hasCompactSupport κC
  obtain ⟨U,_,trace,smooth,Lt⟩ :=
    actualS1_native_shift_mollifier_keeps_the_exact_weak_height_at_its_own_interior_sample_derivatives
      u κ (closure V) (ε•d) ε M M₀ uL uB κD κC κ₀ mass supp
  let w := actualS1NativeShiftAverage U κ (ε•d)
  refine ⟨ε,φ,U,Ez,rfl,trace,smooth,?_⟩
  intro x X
  have openFit (y : SpaceModel) (Y : ‖y‖≤ε) : x+ε•d-y∈V := fit ε Ez x X y Y
  obtain ⟨_,I,D,near⟩ := Lt x (KV X) (fun y Y=>interior_maximal subset_closure Vo (openFit y Y))
  have size : ‖ε•d‖+ε=ε*B := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ε₁]
    dsimp only [B]
    ring
  have hnear : |w x-u x|≤R/2 := near.trans (by rw [size]; nlinarith only [take _ lB])
  have cur : (w x,x)∈Q := buffer x X (w x) (hnear.trans ((half_le_self R₀.le).trans rr.2.1))
  refine ⟨(closure_mono VO) (KV X),hnear.trans_lt ((half_lt_self R₀).trans_le rr.1),cur,?_⟩
  intro v vN causal sign
  let δ := ε*J
  have δp : (1+2*(L:ℝ))*(‖ε•d‖+ε)≤δ := by
    have eq' : (1+2*(L:ℝ))*(‖ε•d‖+ε)=δ := by rw [size]; dsimp only [δ,J]; ring
    exact eq'.le
  have csmall : (C:ℝ)*δ≤η := by
    dsimp only [δ]
    exact (show (C:ℝ)*(ε*J)≤R/2 by nlinarith only [take _ cB]).trans
      ((half_le_self R₀.le).trans rr.2.2.1)
  have nsmall : ν*δ≤R/2 := by dsimp only [δ]; nlinarith only [take _ nB]
  have t (y : SpaceModel) (Y : κ y≠0) : x+ε•d-y∈V :=
    openFit y (le_of_not_gt fun H=>Y (supp y H))
  apply actualS1_the_true_native_inward_average_pays_one_strict_margin_on_the_cone_of_its_own_moved_graph
    (closure V) u w κ (ε•d) x (KV X) ε m η ν δ ε₁.le m₀ η₀ ν₀ supp
    (fun y Y=>subset_closure (t y Y)) uL near Q g gL δp csmall pay
    (nsmall.trans ((half_le_self R₀.le).trans rr.2.2.2.1))
    (nsmall.trans ((half_le_self R₀.le).trans rr.2.2.2.2))
    κI κ₀ mass I D v vN cur causal (cross _ cur v vN causal sign)
  have PAE := (ae_restrict_iff' Vo.measurableSet).mp old
  let c := x+ε•d
  have run := MeasureTheory.Measure.measurePreserving_sub_left (volume : Measure SpaceModel) c
  have ae := run.quasiMeasurePreserving.ae PAE
  filter_upwards [ae] with y Y
  intro KY
  have R := Y (t y KY)
  exact ⟨R.1,R.2.1,R.2.2.1 v,R.2.2.2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_same_moved_weak_height_produces_one_genuine_smooth_inward_average_with_its_original_strict_cone_margin
