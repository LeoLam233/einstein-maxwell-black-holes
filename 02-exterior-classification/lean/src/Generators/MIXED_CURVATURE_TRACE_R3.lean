import GEODESIC_ACTUAL_RICCI_SCREEN_R2

open Set Filter Function Matrix
open scoped Topology BigOperators Matrix
namespace EMClassification
noncomputable section

theorem LightScreen.trace_eq_with_radical_eigenvalue
    {B : ChartBilinear} {k X Y : SpaceTimeModel} (h : LightScreen B k X Y)
    (hs : ∀ u v, B u v = B v u) (hk : B k k = 0)
    {t : SpaceTimeModel} (ht : B k t ≠ 0)
    (A : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel) (a : ℝ)
    (hA : A k = a • k) (hperp : ∀ u, B k (A u) = 0) :
    axisTrace A = a + B X (A X) + B Y (A Y) := by
  obtain ⟨n,h1,h2,h3⟩ := h.transverse hs ht
  have hn : B n k = 1 := (hs n k).trans h1
  have hslot (i : Ix4) : A (eAxis i) i =
      B n (A (eAxis i)) * k i + B X (A (eAxis i)) * X i + B Y (A (eAxis i)) * Y i :=
    congrArg (fun v : SpaceTimeModel => v i)
      (h.decompose hs hk h1 h2 h3 _ (hperp (eAxis i)))
  unfold axisTrace
  simp only [hslot,Finset.sum_add_distrib,axisTrace_pair,hA,map_smul,hn,smul_eq_mul,mul_one]

theorem horizon_generator_curvature_radical_eigenvalue_eq_mixed_Ricci
    {G : Cov2} {x k X Y Z t : SpaceTimeModel} {e : ℝ}
    (hN : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y)
    (hScreen : LightScreen (chartB G x) k X Y)
    (hk : chartB G x k k = 0) (ht : chartB G x k t ≠ 0)
    (hL : chartR G x k Z k = e • k)
    (hX : ∃ r : ℝ, chartR G x X Z k = r • k)
    (hY : ∃ r : ℝ, chartR G x Y Z k = r • k) :
    (fun i => k i) ⬝ᵥ (Matrix.of (ricci G x) *ᵥ fun j => Z j) = e := by
  have hM := hN.self_of_nhds
  let A := chartR_first G x Z k
  have hTr := hScreen.trace_eq_with_radical_eigenvalue hM.symm hk ht A e hL
    (fun u => hM.perp hN u Z k)
  obtain ⟨cx,hx⟩ := hX
  obtain ⟨cy,hy⟩ := hY
  have hxZ : chartB G x X (A X) = 0 := by
    change chartB G x X (chartR G x X Z k) = _
    rw [hx,map_smul,(hM.symm X k).trans hScreen.kX,smul_zero]
  have hyZ : chartB G x Y (A Y) = 0 := by
    change chartB G x Y (chartR G x Y Z k) = _
    rw [hy,map_smul,(hM.symm Y k).trans hScreen.kY,smul_zero]
  rw [hxZ,hyZ,add_zero,add_zero] at hTr
  exact (chartR_full_trace G x hM.Γ Z k).symm.trans hTr

end
end EMClassification
#print axioms EMClassification.horizon_generator_curvature_radical_eigenvalue_eq_mixed_Ricci
